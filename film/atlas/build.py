"""Pack an offline graph browser with the actual wire permutation and two maps."""

import base64
import gzip
import json
import sys
from pathlib import Path
import numpy as np

folder = Path(sys.argv[1])


def pack():
    original = np.memmap(folder / "ports.u32", mode="r", dtype="<u4")
    values = original.copy()
    values[2:] -= original[:-2]
    # Byte planes of differences two positions apart compress the regular runs.
    chunks = []
    for k in range(0, len(values), 262144):
        raw = values[k : k + 262144].view("u1").reshape(-1, 4).T.tobytes()
        chunks.append(
            base64.b64encode(gzip.compress(raw, compresslevel=4, mtime=0)).decode()
        )
    return chunks


def image(name):
    return (
        "data:image/png;base64,"
        + base64.b64encode((folder / name).read_bytes()).decode()
    )


template = Path(__file__).with_name("view.html.in").read_text()
out = (
    template.replace("@@FACTS@@", (folder / "structure.json").read_text())
    .replace("@@LAYOUT@@", (folder / "layout.json").read_text())
    .replace("@@SCALE@@", (folder / "scaling.json").read_text())
    .replace("@@MAP@@", image("all-edges.png"))
    .replace("@@MATRIX@@", image("adjacency-4096.png"))
    .replace("@@PORTS@@", json.dumps(pack()))
)
(folder / "Explore.html").write_text(out)
