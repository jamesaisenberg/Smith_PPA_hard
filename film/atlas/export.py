"""Stream the canonical one-edge build and the two tours. No NetworkX objects."""

import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from records import normalize  # noqa: E402
from construction import compile_packed, summary, write_tour, text_file  # noqa: E402


def export(out):
    start = time.monotonic()
    out.mkdir(parents=True, exist_ok=True)
    source = (ROOT / "python/one-edge.json").read_text()
    p, trivial = normalize(json.loads(source))
    assert trivial is None
    g = compile_packed(p)
    numbers = summary(g)
    assert numbers == json.loads((ROOT / "checks/example.json").read_text())["graph"]
    assert all(
        list(g.special[a]) == list(range(a, a + len(seq)))
        for a, seq in g.special.items()
    )
    n = g.order
    left, right = p.endpoint("0"), p.endpoint("1")
    facts = dict(
        **numbers,
        public=next(iter(g.public)),
        rings=g.children,
        given_bits=left[1],
        alternative_bits=right[1],
        selector=p.y,
    )
    (out / "input.json").write_text(source)
    (out / "structure.json").write_text(json.dumps(facts, indent=2) + "\n")
    assert sys.byteorder == "little" and g.ports.itemsize == 4
    with (out / "ports.u32").open("wb") as f:
        g.ports.tofile(f)
    print("Packed", numbers, "in", time.monotonic() - start, flush=True)
    if not (out / "graph.txt.gz").exists():
        part = out / "graph.partial.gz"
        with text_file(part, "w") as f:
            f.write(f"{n * 2} {g.size * 2}\n")
            for i, (u, v) in enumerate(g.edges(False), 1):
                f.write(f"{u} {v}\n")
                if not i % 10000000:
                    print(i, "edges", round(time.monotonic() - start, 1), flush=True)
        assert i == 2 * g.size
        part.rename(out / "graph.txt.gz")
    for name, second in [("given", left), ("alternative", right)]:
        dest = out / (name + ".txt.gz")
        if not dest.exists():
            part = out / (name + ".partial.gz")
            write_tour(part, 2 * n, g.tour(False, left, second))
            part.rename(dest)
            print(name, "tour", round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    export(Path(sys.argv[1]))
