"""Run the 68-million-vertex demo. Use check.py for the quick tests."""

import json
from itertools import chain

from construction import compile_packed, summary
from records import EXAMPLE, normalize


def run():
    program, solved = normalize(EXAMPLE)
    assert solved is None
    g = compile_packed(program)
    print(json.dumps(summary(g), indent=2), flush=True)
    assert len(g.public) == 1
    print("Public root position", next(iter(g.public)), flush=True)
    assert list(x for x, *_ in g.children) == program.coords
    for name in ("0", "1", "00", "01", "10", "11"):
        e = [program.endpoint(i) for i in name]
        marked = len(e) == 1
        tour = g.tour(marked, *e)
        if name == "10":
            # A valid answer does not have to start at the prescribed vertex.
            first = next(tour)
            tour = chain(tour, [first])
        out = g.check(marked, tour)
        decoded = program.decode(out, "0" if "1" in name else None)
        assert decoded == list(name)
        print(
            "Checked",
            "marked" if marked else "ordinary",
            name,
            "decoded",
            decoded,
            flush=True,
        )
    print(
        "All six tours checked against the emitted graph streams.\nDegree checks passed for each tour, including both hubs in the doubled graph."
    )


if __name__ == "__main__":
    run()
