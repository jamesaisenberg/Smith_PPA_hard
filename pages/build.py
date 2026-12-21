"""Build the Pages branch from a committed source tree, two films and a zoom clip."""

import argparse
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
import shutil
import subprocess
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo

root = Path(__file__).resolve().parents[1]
earlier = "8ed3f2bd7f14f61bcc6b5a6ccf7353d77ec6672d"
repo = "https://github.com/jamesaisenberg/Smith_PPA_hard"
media_names = (
    "SMITH-construction.mp4",
    "SMITH-worked-example.mp4",
    "smith-ring-zoom.mp4",
)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=root).decode().strip()


def chapters(movie, prefix, count):
    info = json.loads(
        subprocess.check_output(
            ["ffprobe", "-v", "error", "-show_chapters", "-of", "json", str(movie)]
        )
    )
    assert len(info["chapters"]) == count
    links = []
    for i, ch in enumerate(info["chapters"], 1):
        start = float(ch["start_time"])
        m, s = divmod(int(start), 60)
        title = escape(ch["tags"]["title"])
        slug = f"{prefix}-{i}"
        links.append(
            f'<li><a id="{slug}" href="#{slug}" data-start="{start}"><time>{m:02d}:{s:02d}</time>{title}</a></li>'
        )
    return "<ol>" + "\n".join(links) + "</ol>"


def archive(out):
    # Pin the earlier site so bookmarks with old chapter numbers keep their meaning.
    folder = out / "earlier"
    folder.mkdir()
    for name in git("ls-tree", "--name-only", earlier).splitlines():
        if name == ".nojekyll":
            continue
        with (folder / name).open("wb") as f:
            subprocess.run(
                ["git", "show", f"{earlier}:{name}"], cwd=root, stdout=f, check=True
            )
    for p in [folder / "index.html", folder / "graph.html"]:
        label = '<div style="padding:10px 16px;background:#fff1ce;color:#163746;font:16px system-ui">Earlier construction · 68,046,004 vertices · <a style="color:#006458" href="../">See the simplified proof</a></div>'
        p.write_text(p.read_text().replace("<header>", label + "<header>", 1))
    # Keep the original atlas and third film at the original paths too.
    for name in ("full-graph.vtt", "full-graph.jpg", "SMITH-full-graph.mp4"):
        shutil.copyfile(folder / name, out / name)
    (out / "graph.html").write_text(
        (folder / "graph.html").read_text().replace('href="../"', 'href="./"')
    )


def build(out, media):
    rev = git("rev-parse", "HEAD")
    if git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("Use a clean commit for a versioned site.")
    if out.exists() and any(out.iterdir()):
        raise SystemExit("Choose an empty output directory.")
    out.mkdir(exist_ok=True, parents=True)
    (out / ".nojekyll").touch()
    files = """
      LICENSE LICENSE-CC-BY-4.0 NOTICE
      paper/smith.tex paper/smith.pdf paper/references.bib
      guide/smith-statement.pdf guide/dependencies.jsonl
      guide/CSLib-Frontier-LICENSE.txt guide/CSLib-Frontier-NOTICE.txt
      explorer/index.html explorer/graph.js explorer/show.js
      explorer/tour-00.txt explorer/tour-01.txt explorer/edges.csv
      film/proof.jpg film/example.jpg film/proof.vtt film/example.vtt
      film/Speech.html film/Worked-example-speech.html film/Captions.srt film/Worked-example.srt
      film/Transcript.md film/Worked-example.md checks/python.log checks/lean-python.log
    """.split()
    for name in files:
        (out / name).parent.mkdir(exist_ok=True)
        shutil.copyfile(root / name, out / name)
    for name in ("style.css", "player.js"):
        shutil.copyfile(root / "pages" / name, out / name)
    for name in media_names:
        shutil.copyfile(media / name, out / "film" / name)
    for dest, src in {
        "smith.pdf": "paper/smith.pdf",
        "smith-statement.pdf": "guide/smith-statement.pdf",
        "SMITH-construction.mp4": "film/SMITH-construction.mp4",
        "SMITH-worked-example.mp4": "film/SMITH-worked-example.mp4",
        "poster.jpg": "film/proof.jpg",
        "worked-example.jpg": "film/example.jpg",
        "captions.vtt": "film/proof.vtt",
        "worked-example.vtt": "film/example.vtt",
    }.items():
        shutil.copyfile(out / src, out / dest)
    # Only tracked Lean sources, the manifest, checks, and notices are distributed.
    sources = git("ls-tree", "-r", "--name-only", rev, "lean").splitlines()
    assert sum(p.endswith(".lean") and "/checks/" not in p for p in sources) == 319
    with ZipFile(out / "smith-lean-complete.zip", "w") as z:
        for name in sources:
            assert ".lake/" not in name and not name.endswith((".olean", ".ilean"))
            member = ZipInfo(name.replace("lean/", "smith-lean-complete/", 1))
            member.external_attr = (
                0o100755 if name.endswith(".sh") else 0o100644
            ) << 16
            z.writestr(member, (root / name).read_bytes(), compress_type=ZIP_DEFLATED)
    page = (root / "pages/index.html").read_text()
    page = page.replace(
        "@@PROOF@@", chapters(out / "film" / media_names[0], "proof", 28)
    )
    page = page.replace(
        "@@EXAMPLE@@", chapters(out / "film" / media_names[1], "example", 10)
    )
    page = page.replace("@@GIT@@", f"{repo}/tree/{rev}").replace("@@SHORT@@", rev[:7])
    page = re.sub(r'/tree/([a-f0-9]{40})/([^"]+\.(?:md|lean))"', r'/blob/\1/\2"', page)
    assert "@@" not in page
    (out / "index.html").write_text(page)
    archive(out)
    (out / "revision.txt").write_text(rev + "\n")
    with (out / "SHA256SUMS").open("w") as f:
        for p in sorted(out.rglob("*")):
            if p.is_file() and p.name != "SHA256SUMS":
                assert p.stat().st_size < 100 * 2**20, p
                digest = sha256()
                with p.open("rb") as stream:
                    for block in iter(lambda: stream.read(1 << 20), b""):
                        digest.update(block)
                print(digest.hexdigest(), p.relative_to(out), sep="  ", file=f)
    print("Built", out, "from", rev)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--media", type=Path, default=root / "film")
    args = parser.parse_args()
    build(args.output.resolve(), args.media.resolve())
