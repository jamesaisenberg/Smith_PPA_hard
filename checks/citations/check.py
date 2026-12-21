"""Match the revised ledger to the TeX, BibTeX output and printed reference numbers."""

import re
import subprocess
from pathlib import Path


def readrevision(workdir):
    keyfiles = list(
        re.findall(r"\\bibitem\{(.*?)\}", (workdir / "smith.bbl").read_text())
    )
    source = (workdir / "smith.tex").read_text()
    mlist = list(re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", source))
    keys = [
        (source[: m.start()].count("\n") + 1, k) for m in mlist for k in m[1].split(",")
    ]
    pages = (
        subprocess.check_output(
            ["pdftotext", "-layout", str(workdir / "smith.pdf"), "-"]
        )
        .decode()
        .split("References\n")[0]
        .split("\f")
    )
    loc = []
    for i, p in enumerate(pages, 1):
        for mm in re.finditer(r"\[(\d+)(?:,\s*(\d+)\])?", p):
            if mm.end() < len(p) and not (p[mm.end()] in ",]" or mm[2]):
                continue
            for m in mm.groups():
                if m:
                    loc.append((keyfiles[int(m) - 1], i, int(m)))
    assert len(loc) == len(keys), (len(loc), len(keys), loc)
    assert [m[0] for m in loc] == [k for _, k in keys]
    assert (
        len(set(k for _, k in keys))
        == len(keyfiles)
        == len(
            set(re.findall(r"@\w+\{([^,]+),", (workdir / "references.bib").read_text()))
        )
    )
    return [
        (j + 1, line, k, loc[j][1], loc[j][2]) for j, (line, k) in enumerate(keys)
    ], len(mlist)


if __name__ == "__main__":
    import hashlib
    import collections
    import csv

    here = Path(__file__).resolve().parent
    data, commands = readrevision(here.parent.parent / "paper")
    notes = (here / "README.md").read_text()
    assert (
        hashlib.sha256(
            (here.parent.parent / "paper/smith.tex").read_bytes()
        ).hexdigest()
        in notes
    )
    for _, line, _, page, bib in data:
        assert (
            f"**[{bib}]** · p. {page} · [line {line}](../../paper/smith.tex#L{line})"
            in notes
        )
    records = list(csv.DictReader((here / "coverage.csv").open()))
    assert len(records) == len(data)
    for (n, line, key, page, bib), r in zip(data, records):
        assert (n, line, key, page, bib) == (
            int(r["ID"]),
            int(r["line"]),
            r["key"],
            int(r["page"]),
            int(r["bib"]),
        )
    print(
        f"{len(data)} occurrences across {commands} citation commands, {len(set(x[2] for x in data))} works"
    )
    print(collections.Counter(r["verdict"] for r in records))
