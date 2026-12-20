"""Bundle the checked example into a self-contained page, with no network requests."""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def document():
    data = json.loads((HERE.parent / "checks/example.json").read_text())
    template = (HERE / "page.html.in").read_text()
    return (
        template.replace("/* STYLE */", (HERE / "screen.css").read_text())
        .replace("/* SCRIPT */", (HERE / "explore.js").read_text())
        .replace("/* EXAMPLE */", json.dumps(data, separators=(",", ":")))
    )


if __name__ == "__main__":
    (HERE / "index.html").write_text(document())
