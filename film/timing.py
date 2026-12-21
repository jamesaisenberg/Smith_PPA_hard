import json
import re
import textwrap
import wave
from script import D, F, FPS, captions, example, plain, scenes, title, transcript
from speech_map import write_score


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
            while (
                len(" ".join(words[:n])) > 78
                or len(
                    textwrap.wrap(
                        " ".join(words[:n]),
                        42,
                        break_long_words=False,
                        break_on_hyphens=False,
                    )
                )
                > 2
            ):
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
        2.3 + len(a) ** 0.78 + 3 * (a[-1] in "?!.,") + 6 * (a.strip(",.!?") == "PPA")
        for a in s.split()
    )


def screen_text(raw):
    # A few of the scored breaths introduce appositives or lists. Mark
    # those in print while leaving the phonemes and timings untouched.
    for phrase in ("position R", "what to look for", "position on the path",
                   "a returned tour", "the public change", "the two apart",
                   "goes up by one", "four tours", "the answer"):
        if phrase in ("what to look for", "four tours", "the answer"):
            symbol = " — "
        else:
            symbol = ", "
        raw = raw.replace(phrase+" ~ ", phrase+symbol)
    return plain(raw)


def balanced(text):
    if len(text) <= 42:
        return text
    words = text.split()
    pairs = [(" ".join(words[:i]), " ".join(words[i:])) for i in range(1,len(words))]
    def cost(pair):
        left, right = pair
        return (abs(len(left)-len(right)) - 11 * left.endswith((",", ".", "?", "—"))
                + 9 * (left.split()[-1] in ("a","the","of","an","and","to","from")))
    candidates = [p for p in pairs if max(map(len,p))<=42]
    return "\n".join(min(candidates,key=cost)) if candidates else textwrap.fill(text,42)


def subtitles(txt, name, n, speed, first):
    """Use measured sentence boundaries. Estimate breaks within a sentence."""
    spec = json.loads(name.with_suffix(".json").read_text())
    assert screen_text(spec["spec"]["score"]) == txt, "Refresh the speech first."
    groups = re.split(r"(?<=[.!?]) ", txt)
    offset = 0
    intervals = []
    for sentence, (duration, pause) in zip(groups, spec["lengths"], strict=True):
        parts = chunks(sentence)
        weights = list(map(weight, parts))
        t = first + offset / (24000 * speed)
        for line, units in zip(parts, weights):
            end = t + duration * units / sum(weights) / (24000 * speed)
            if (
                intervals
                and len(intervals[-1][2]) + 1 + len(line) < 74
                and (intervals[-1][1] - intervals[-1][0] < 1.3 or end - t < 1.3)
            ):
                intervals[-1][1] = end
                intervals[-1][2] += " " + line
            else:
                intervals.append([t, end, line])
            t = end
        offset += duration + pause
    assert offset == round(n * 24000)
    for start, end, line in intervals:
        yield start, end, line


if __name__ == "__main__":
    tracks = []
    for i, sc in enumerate(scenes, 1):
        for j, line in enumerate(sc[1:]):
            name = D / "audio" / ("%02d%d.wav" % (i, j))
            with wave.open(str(name)) as f:
                assert f.getframerate() == 24000
                tracks.append(
                    (i, j, f.getnframes() / 24000, name, screen_text(line.split("|")[-1]))
                )
    gap = [2.25 if j == 3 else 1.48 for i, j, *_ in tracks]
    if not example:
        from chapters import chapters, holds

        assert len(chapters) == len(scenes)
        for k, (i, j, *_) in enumerate(tracks):
            gap[k] += holds.get(chapters[i - 1][1], (0, 0, 0, 0))[j]
    total = sum(t[2] for t in tracks)
    speed = 1.0
    print("speech seconds", total, "tempo", speed, flush=True)
    time = frame = 0
    tim = []
    caps = []
    ch = [
        ";FFMETADATA1",
        "title=" + title,
        "artist=SMITH research walkthrough",
    ]
    md = [
        "# " + title,
        "",
        "We follow a single LEAF edge through the compiler and read the answer back from a second tour. At 06:14, follow [the ring for bit 68](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/#y)."
        if example
        else "The one-edge example and all notation follow the [article](../paper/smith.pdf). Chapter 3 covers membership, Chapter 5 gives a roadmap for hardness, and Chapter 28 explains the formal result.",
        "",
        "[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) · [Film source and rendering instructions](README.md)",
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
        first = start + (0.52 if j == 0 else 0.34)
        for t, z, a in subtitles(txt, name, n, speed, first):
            caps.extend(
                [
                    str(len(caps) // 4 + 1),
                    stamp(t, True) + " --> " + stamp(z, True),
                    balanced(a),
                    "",
                ]
            )
    print(frame, "frames,", frame / FPS, "seconds")
    ch.extend([f"END={round(frame / FPS * 1000)}", "title=" + scenes[-1][0]])
    md.extend(
        [
            "---",
            "",
            "Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/compact_graph.py). The [Lean guide](../guide/smith-statement.pdf) explains which steps are formalized. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.",
        ]
    )
    (F / transcript).write_text("\n".join(md) + "\n")
    (F / captions).write_text("\n".join(caps))
    (D / "chapters.txt").write_text("\n".join(ch) + "\n")
    (D / "timing.json").write_text(json.dumps(tim))
    write_score(tim, stamp)
    with wave.open(str(D / "sound.wav"), "wb") as wav:
        wav.setparams((1, 2, 24000, 0, "NONE", ""))
        for (i, j, n, name, txt), (_, _, a, b) in zip(tracks, tim):
            with wave.open(str(name), "rb") as src:
                c = src.readframes(src.getnframes())
            offset = round(24000 * (0.52 if j == 0 else 0.34))
            post = (b - a) * (24000 // FPS) - len(c) // 2 - offset
            assert post >= 0
            wav.writeframes(b"\0\0" * offset + c + b"\0\0" * post)
