"""Compile a circuit LEAF input into odd-degree SMITH and check tours."""

import argparse
import gzip
import json
from pathlib import Path

from compact_graph import compile_packed
from darts import normalize, recover
from records import EXAMPLE, require


def read_tour(stream, size):
    """Accept a size-prefixed export or a bare explorer list (one vertex per line)."""
    first = int(stream.readline())
    if first != size:
        yield first
    yield from map(int, stream)


def answer(tape, fallback, marked, decoded):
    names = tape.decode(decoded)
    require(
        "1" in names, "the candidate is the supplied cycle up to rotation or reversal"
    )
    if not marked:
        return recover(tape, fallback, decoded)
    return fallback if fallback is not None else names


def text_file(path, mode):
    if str(path).endswith(".gz"):
        return gzip.open(path, mode + "t", encoding="ascii", compresslevel=2)
    return open(path, mode, encoding="ascii")


def write_tour(path, size, vertices):
    with text_file(path, "x") as f:
        f.write(f"{size}\n")
        for i, v in enumerate(vertices, 1):
            f.write(f"{v}\n")
        require(i == size, "tour length mismatch")


def summary(model):
    return {
        "root_commands": model.end // 2 - 1,
        "storage_children": len(model.children),
        "chorded_child_vertices": [len(o) for o in model.special.values()],
        "hub_degree": len(model.ports),
        "marked_edge": [model.s, model.hub],
        "marked_vertices": model.order,
        "marked_edges": model.size,
        "ordinary_vertices": 2 * model.order,
        "ordinary_edges": 2 * model.size,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input",
        nargs="?",
        type=Path,
        help="JSON neighbor circuits with zero as the distinguished name",
    )
    parser.add_argument(
        "--variant", choices=["marked", "ordinary", "both"], default="both"
    )
    parser.add_argument(
        "--example-leaf",
        help="optional known second leaf for a round-trip demonstration",
    )
    parser.add_argument(
        "--candidate", type=Path, help="check an external cycle, as a text vertex list"
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="compile the wiring but skip tour checks",
    )
    parser.add_argument(
        "--write-dir",
        type=Path,
        help="optional export to a new directory (potentially very large)",
    )
    opts = parser.parse_args()
    try:
        spec = json.loads(opts.input.read_text()) if opts.input else EXAMPLE
        records, solved = normalize(spec)
        given = "0" * records.n
        first = records.endpoint(given)
        alternate = opts.example_leaf
        if alternate is None and not opts.input and not opts.candidate:
            alternate = "1"
        second = None
        if alternate is not None:
            require(alternate != given, "please specify another leaf")
            second = records.endpoint(alternate)
        if opts.candidate or opts.write_dir:
            require(
                opts.variant != "both",
                "choose one variant for candidate checking or export",
            )
            require(not opts.summary_only, "summary only skips export and verification")
        model = compile_packed(records)
        info = summary(model)
        info["trivial_answer"] = solved
        print(json.dumps(info, indent=2), flush=True)
        if opts.summary_only:
            return
        for marked in (
            [True, False] if opts.variant == "both" else [opts.variant == "marked"]
        ):
            variant = "marked" if marked else "ordinary"
            k = 1 if marked else 2
            known = model.check(marked, model.tour(marked, first))
            names = records.decode(known)
            require(names == given * k, "supplied tour decodes incorrectly")
            print(variant, "verified given", names, flush=True)
            if second:
                alt = model.tour(marked, second if marked else first, second)
                decoded = model.check(marked, alt)
                names = records.decode(decoded)
                require(
                    names == given * (k - 1) + alternate,
                    "alternative decodes incorrectly",
                )
                print(
                    variant,
                    "verified example",
                    names,
                    "source answer",
                    repr(answer(records, solved, marked, decoded)),
                    flush=True,
                )
            if opts.candidate:
                with text_file(opts.candidate, "r") as f:
                    decoded = model.check(marked, read_tour(f, model.order * k))
                    names = records.decode(decoded)
                print(
                    variant,
                    "verified alternative",
                    names,
                    "source answer",
                    repr(answer(records, solved, marked, decoded)),
                )
            if opts.write_dir:
                folder = opts.write_dir
                folder.mkdir(parents=True, exist_ok=False)
                (folder / "input.json").write_text(json.dumps(spec, indent=2) + "\n")
                (folder / "summary.json").write_text(
                    json.dumps(dict(info, variant=variant), indent=2) + "\n"
                )
                with text_file(folder / "graph.txt.gz", "x") as f:
                    f.write(f"{model.order * k} {model.size * k}\n")
                    for u, v in model.edges(marked):
                        f.write(f"{u} {v}\n")
                write_tour(
                    folder / "given.txt.gz", model.order * k, model.tour(marked, first)
                )
                if second:
                    write_tour(
                        folder / "alternative.txt.gz",
                        model.order * k,
                        model.tour(marked, second if marked else first, second),
                    )
    except (KeyError, TypeError, ValueError, OSError, EOFError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
