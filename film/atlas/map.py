"""The two projections of the full graph. Run inside the export folder."""

from pathlib import Path
import json
import math
import subprocess
import sys

import numpy as np
from PIL import Image, ImageDraw

d = json.loads(Path("structure.json").read_text())
rings = []
for j, (bit, m, a, b) in enumerate(d["rings"]):
    theta = j * math.pi * (3 - math.sqrt(5)) + 0.3
    rad = 34 * math.sqrt(j + 0.5)
    x, y = 1024 + rad * math.cos(theta), 1024 + rad * math.sin(theta)
    r = round(min(23, 11 + math.log2((b - a) / 3200) * 2), 2)
    rings.append((bit, m, a, b, round(x, 3), round(y, 3), r))
Path("layout.json").write_text(json.dumps(rings))
if len(sys.argv) > 1:
    subprocess.run(
        [sys.argv[1]],
        input="".join(" ".join(map(str, row)) + "\n" for row in rings),
        text=True,
        check=True,
    )


def layer(name):
    return np.memmap(name + ".f32", dtype=np.float32, mode="r", shape=(2048, 2048))


def blend(canvas, a, rgb):
    a = np.clip(a, 0, 1)
    for i, v in enumerate(rgb):
        canvas[:, :, i] += a * (v - canvas[:, :, i])


base = (7, 17, 30)
rgb = np.zeros((2048, 2048, 3), dtype=np.float32)
rgb[:] = base
blend(rgb, np.log1p(layer("spokes") / 2700) * 0.36, (94, 106, 202))
blend(rgb, np.log1p(layer("wires") / 4200) * 0.28, (64, 170, 192))
blend(rgb, np.log1p(layer("pairs")) / 7, (117, 166, 255))
blend(rgb, np.log1p(layer("storage")) / 5.3, (82, 239, 196))
blend(rgb, np.log1p(layer("root")) / 6.1, (255, 208, 112))
one = Image.fromarray(np.uint8(rgb))
one.save("half.png")
both = Image.new("RGB", (4352, 2048), base)
both.paste(one)
both.paste(one.transpose(Image.Transpose.FLIP_LEFT_RIGHT), (2304, 0))
pen = ImageDraw.Draw(both)
for y in (838, 1210):
    pen.line((2018, y, 4351 - 2018, y), fill="#f8e6b9", width=5)
    for x in (2018, 4351 - 2018):
        pen.ellipse((x - 12, y - 12, x + 12, y + 12), fill="#ffe088")
both.save("all-edges.png")
del both, rgb
raw = np.memmap("matrix.u32", dtype="<u4", mode="r", shape=(4096, 4096))
for n in (4096, 1024):
    b = 4096 // n
    v = raw if b == 1 else raw.reshape(n, b, n, b).sum(axis=(1, 3), dtype="u4")
    assert v.sum() == 238160360
    lut = np.array(
        [
            [7, 17, 30],
            [44, 85, 120],
            [66, 196, 185],
            [178, 247, 210],
            [255, 205, 109],
            [255, 242, 217],
        ]
    )
    a = np.zeros((n, n, 3), dtype=np.uint8)
    for i in range(0, n, 256):
        z = np.log1p(v[i : i + 256])
        for k in range(3):
            a[i : i + 256, :, k] = np.interp(z, [0, 0.69, 3.5, 6, 9, 16], lut[:, k])
    Image.fromarray(a).save(f"adjacency-{n}.png")
