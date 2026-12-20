import json
import subprocess as sp
import sys
import time

from draw import H, W, frame
from PIL import Image
from script import example, atlas, FPS, D

if example:
    from worked import frame
elif atlas:
    from full_view import frame


def preview(lo, hi, suffix=""):
    thumb = 480
    sheet = Image.new("RGB", (thumb * 4, (hi - lo + 1) * thumb * 9 // 16))
    for i in range(lo, hi + 1):
        for j in range(4):
            fr = frame(i, j, 0.72)
            im = Image.frombuffer("RGB", (W, H), fr.get_data(), "raw", "BGRX", 0, 1)
            sheet.paste(
                im.resize((thumb, thumb * 9 // 16)),
                (j * thumb, (i - lo) * thumb * 9 // 16),
            )
    sheet.save(D / f"previews/sheet{lo}{suffix}.jpg", quality=93)


def render(lo, hi):
    start = time.monotonic()
    timing = json.loads((D / "timing.json").read_text())
    for i in range(lo, hi + 1):
        dest = D / "segments" / f"{i:02d}.mp4"
        proc = sp.Popen(
            [
                "ffmpeg",
                "-nostdin",
                "-loglevel",
                "error",
                "-y",
                "-filter_threads",
                "1",
                "-f",
                "rawvideo",
                "-pixel_format",
                "bgr0",
                "-s",
                f"{W}x{H}",
                "-framerate",
                str(FPS),
                "-i",
                "pipe:0",
                "-an",
                "-c:v",
                "libx264",
                "-preset",
                "veryfast",
                "-threads",
                "3",
                "-crf",
                "16",
                "-g",
                str(FPS * 4),
                "-pix_fmt",
                "yuv420p",
                str(dest),
            ],
            stdin=sp.PIPE,
        )
        for n, j, a, b in timing:
            if i != n:
                continue
            for k in range(b - a):
                surf = frame(n, j, (k + 0.5) / (b - a))
                proc.stdin.write(surf.get_data())
        proc.stdin.close()
        assert proc.wait() == 0
        print(
            "Completed",
            dest,
            "in",
            round(time.monotonic() - start, 1),
            "seconds cumulative",
            flush=True,
        )


if __name__ == "__main__":
    (preview if sys.argv[1] == "check" else render)(*map(int, sys.argv[2:]))
