import json
import os
import re
import subprocess as sp
import textwrap
import wave
from pathlib import Path

F = Path(__file__).resolve().parent
D = Path(os.getenv("SMITH_BUILD", F / "build")).resolve()
for sub in ["segments", "audio", "previews"]:
    (D / sub).mkdir(parents=True, exist_ok=True)

F.mkdir(exist_ok=True)
FPS = 15
scenes = [i.splitlines() for i in (F / "story.txt").read_text().strip().split("\n\n")]


def stamp(t, sub=False):
    msec = round(1000 * t)
    h, m = divmod(msec, 3600000)
    m, s = divmod(m, 60000)
    s, f = divmod(s, 1000)
    return f"{h:02d}:{m:02d}:{s:02d},{f:03d}" if sub else f"{m:02d}:{s:02d}"


def chunks(text):
    s = []
    for sentence in re.split(r"(?<=[.!?]) ", text):
        words = sentence.split()
        while words:
            n = len(words)
            while len(" ".join(words[:n])) > 78:
                n -= 1
            if n < len(words):
                good = [
                    j
                    for j in range(max(2, n // 2), n + 1)
                    if words[j - 1].endswith(",")
                ]
                if good:
                    n = max(good)
                elif len(words) - n < 4:
                    n -= 2
            s.append(" ".join(words[:n]))
            words = words[n:]
    out = []
    for word in s:
        if out and len(out[-1]) + 1 + len(word) <= 74:
            out[-1] += " " + word
        else:
            out.append(word)
    return out


def weight(s):
    return sum(
        2.3 + len(a) ** 0.78 + 3 * (a[-1] in "?!.,") + 6 * (a in ["PPAD", "PPA"])
        for a in s.split()
    )


if __name__ == "__main__":
    tracks = []
    for i, sc in enumerate(scenes, 1):
        for j, line in enumerate(sc[1:]):
            name = D / "audio" / ("%02d%d.wav" % (i, j))
            with wave.open(str(name)) as f:
                assert f.getframerate() == 24000
                tracks.append((i, j, f.getnframes() / 24000, name, line.split("|")[-1]))
    gap = [1.78 if j == 3 else 1.13 for i, j, *_ in tracks]
    total = sum(t[2] for t in tracks)
    speed = total / (1200 - sum(gap))
    print("speech seconds", total, "tempo", speed, flush=True)
    time = frame = 0
    tim = []
    caps = []
    ch = [
        ";FFMETADATA1",
        "title=How a second tour reveals a leaf",
        "artist=SMITH research walkthrough",
    ]
    md = [
        "# How a second tour reveals a leaf",
        "",
        "The one-edge example and all notation follow the [article](../paper/smith.pdf). The film explains the hardness construction. The upper bound uses the classical rotation argument.",
        "",
        "[Explore the construction](../explorer/index.html) · [Film source and rendering instructions](README.md)",
        "",
    ]
    for k, (i, j, n, name, txt) in enumerate(tracks):
        time += n / speed + gap[k]
        end = round(time * FPS)
        start = frame / FPS
        if not j:
            if i > 1:
                ch.extend([f"END={round(start * 1000)}", "title=" + scenes[i - 2][0]])
            ch.extend(["[CHAPTER]", "TIMEBASE=1/1000", f"START={round(start * 1000)}"])
            md.extend([f"## {stamp(start)}  ·  {scenes[i - 1][0]}", ""])
        md.extend([txt, ""])
        tim.append([i, j, frame, end])
        frame = end
        subtitles = chunks(txt)
        t = start + (0.52 if j == 0 else 0.34)
        dur = n / speed
        w = sum(weight(a) for a in subtitles)
        for a in subtitles:
            z = t + dur * weight(a) / w
            caps.extend(
                [
                    str(len(caps) // 4 + 1),
                    stamp(t, True) + " --> " + stamp(z, True),
                    textwrap.fill(
                        a, 42, break_long_words=False, break_on_hyphens=False
                    ),
                    "",
                ]
            )
            t = z
    assert frame == 1200 * FPS
    ch.extend(["END=1200000", "title=" + scenes[-1][0]])
    md.extend(
        [
            "---",
            "",
            "Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/construction.py). The [Lean theorem](../lean/SmithOdd/TwoHubs.lean) quantifies over all answers. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice af_heart.",
        ]
    )
    (F / "Transcript.md").write_text("\n".join(md) + "\n")
    (F / "Captions.srt").write_text("\n".join(caps))
    (D / "chapters.txt").write_text("\n".join(ch) + "\n")
    (D / "timing.json").write_text(json.dumps(tim))
    with wave.open(str(D / "sound.wav"), "wb") as wav:
        wav.setparams((1, 2, 24000, 0, "NONE", ""))
        for (i, j, n, name, txt), (_, _, a, b) in zip(tracks, tim):
            c = sp.check_output(
                [
                    "ffmpeg",
                    "-v",
                    "error",
                    "-threads",
                    "1",
                    "-filter_threads",
                    "1",
                    "-i",
                    str(name),
                    "-af",
                    f"atempo={speed:.7f}",
                    "-f",
                    "s16le",
                    "-",
                ]
            )
            offset = round(24000 * (0.52 if j == 0 else 0.34))
            post = (b - a) * (24000 // FPS) - len(c) // 2 - offset
            assert post >= 0
            wav.writeframes(b"\0\0" * offset + c + b"\0\0" * post)
