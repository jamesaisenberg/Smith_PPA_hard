import json
import subprocess as sp

from script import FPS, D, F, scenes, captions, stem

out = D / "verified-film.mp4"
t = json.loads((D / "timing.json").read_text())
dur = [sum(b - a for n, j, a, b in t if n == i) for i in range(1, len(scenes) + 1)]


def info(path):
    return json.loads(
        sp.check_output(
            [
                "ffprobe",
                "-v",
                "error",
                "-show_streams",
                "-show_chapters",
                "-show_format",
                "-of",
                "json",
                str(path),
            ]
        )
    )


lines = ["ffconcat version 1.0"]
for i, n in enumerate(dur, 1):
    part = f"segments/{i:02d}.mp4"
    assert int(info(D / part)["streams"][0]["nb_frames"]) == n
    lines += [f"file '{part}'", f"duration {n / FPS:.8f}"]
(D / "parts.txt").write_text("\n".join(lines) + "\n")
sp.run(
    [
        "ffmpeg",
        "-v",
        "warning",
        "-nostdin",
        "-y",
        "-threads",
        "2",
        "-filter_threads",
        "1",
        "-f",
        "concat",
        "-safe",
        "0",
        "-i",
        str(D / "parts.txt"),
        "-i",
        str(D / "sound.wav"),
        "-i",
        str(F / captions),
        "-f",
        "ffmetadata",
        "-i",
        str(D / "chapters.txt"),
        "-map",
        "0:v:0",
        "-map",
        "1:a:0",
        "-map",
        "2:s:0",
        "-map_metadata",
        "3",
        "-map_chapters",
        "3",
        "-metadata:s:s:0",
        "language=eng",
        "-metadata:s:a:0",
        "language=eng",
        "-metadata:s:s:0",
        "handler_name=English",
        "-c:v",
        "copy",
        "-c:a",
        "aac",
        "-b:a",
        "112k",
        "-af",
        "aresample=48000,volume=1.6dB,alimiter=limit=0.78:level=disabled:latency=1",
        "-c:s",
        "mov_text",
        "-disposition:s:0",
        "0",
        "-movflags",
        "+faststart",
        "-video_track_timescale",
        "24000",
        str(out),
    ],
    check=True,
)
data = info(out)
print(
    len(data["chapters"]),
    "chapters",
    data["format"]["duration"],
    "seconds",
    data["format"]["size"],
    "bytes",
)
print(
    [(s["codec_name"], s.get("duration"), s.get("nb_frames")) for s in data["streams"]]
)
assert (
    len(data["chapters"]) == len(scenes)
    and abs(float(data["format"]["duration"]) - sum(dur) / FPS) < 0.01
)
assert data["streams"][0]["nb_frames"] == str(sum(dur))
assert data["streams"][0]["width"] == 1920 and data["streams"][0]["height"] == 1080
assert data["streams"][2]["codec_name"] == "mov_text"
assert data["streams"][1]["codec_name"] == "aac"
sp.run(
    [
        "ffmpeg",
        "-v",
        "error",
        "-xerror",
        "-nostdin",
        "-threads",
        "2",
        "-i",
        str(out),
        "-map",
        "0:v",
        "-map",
        "0:a",
        "-f",
        "null",
        "-",
    ],
    check=True,
)
print("Decoded complete file without errors.")

out.replace(F / (stem + ".mp4"))
