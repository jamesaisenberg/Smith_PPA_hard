"""Build the public site in a separate GitHub Pages checkout or empty directory."""

import argparse
from html import escape
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FILM = ROOT / "film"

# Hash, navigation label, file stem, captions, poster time, explorer stage by chapter.
# Stage 6 is the ten-position ring in the four-ends panel.
FILMS = [
    (
        "film",
        "Proof",
        "construction",
        "Captions",
        34,
        [
            5,
            5,
            0,
            4,
            4,
            2,
            1,
            3,
            0,
            0,
            1,
            1,
            1,
            1,
            1,
            1,
            6,
            6,
            2,
            2,
            6,
            3,
            3,
            3,
            3,
            3,
            4,
            4,
            4,
        ],
    ),
    (
        "worked-example",
        "Worked example",
        "worked-example",
        "Worked-example",
        155,
        [0, 4, 4, 4, 0, 1, 2, 3, 4],
    ),
    ("full-graph", "Full graph", "full-graph", "Full-graph", 9, [4, 3, 6, 4, 4]),
]


def stamp(seconds):
    return f"{int(seconds) // 60:02d}:{int(seconds) % 60:02d}"


def film_files(out, key, label, stem, captions, frame, stages):
    movie = FILM / f"SMITH-{stem}.mp4"
    subtitle = FILM / f"{captions}.srt"
    poster = "poster.jpg" if key == "film" else f"{key}.jpg"
    track = "captions.vtt" if key == "film" else f"{key}.vtt"
    data = json.loads(
        subprocess.check_output(
            [
                "ffprobe",
                "-v",
                "error",
                "-show_chapters",
                "-show_format",
                "-of",
                "json",
                movie,
            ]
        )
    )
    chapters = data["chapters"]
    assert len(chapters) == len(stages)
    transcript = FILM / ("Transcript.md" if key == "film" else captions + ".md")
    title = transcript.read_text().splitlines()[0].removeprefix("# ")
    links = []
    for i, (ch, stage) in enumerate(zip(chapters, stages, strict=True), 1):
        t = float(ch["start_time"])
        text = escape(ch["tags"]["title"])
        links.append(
            f'<li><a href="#{key}-{i}" data-time="{t}" data-chapter="{i}" data-stage="{stage}"><time>{stamp(t)}</time><span>{text}</span></a></li>'
        )
    shutil.copyfile(movie, out / movie.name)
    subprocess.run(
        ["ffmpeg", "-loglevel", "error", "-y", "-i", subtitle, out / track], check=True
    )
    assert (out / track).read_text().count(" --> ") == subtitle.read_text().count(
        " --> "
    )
    subprocess.run(
        [
            "ffmpeg",
            "-loglevel",
            "error",
            "-y",
            "-threads",
            "1",
            "-ss",
            str(frame),
            "-i",
            movie,
            "-filter_threads",
            "1",
            "-vf",
            "scale=1280:-2",
            "-frames:v",
            "1",
            "-q:v",
            "2",
            out / poster,
        ],
        check=True,
    )
    length = stamp(round(float(data["format"]["duration"])))
    tab = f'<a href="#{key}" data-film="{key}">{label} <time>{length}</time></a>'
    chlinks = "\n".join(links)
    section = f'''<section class="cut" id="cut-{key}" data-title="{escape(title)}" hidden>
  <div class="cinema">
    <div class="screen">
      <video playsinline controls preload="none" poster="{poster}" aria-label="{escape(title)}" width="1920" height="1080">
        <source src="{movie.name}" type="video/mp4">
        <track kind="captions" label="English" src="{track}" srclang="en">
        <a href="{movie.name}">Open the film</a>
      </video>
      <div class="filmmeta"><span>{length} &nbsp; · &nbsp; English captions</span><a href="{movie.name}" download>Download MP4 ↓</a></div>
    </div>
    <div class="contents">
      <h2>Chapters</h2>
      <ol aria-label="Jump to a chapter">{chlinks}</ol>
    </div>
  </div>
</section>'''
    return tab, section


def build(out, atlas):
    if out.resolve().is_relative_to(ROOT):
        raise ValueError("Choose a separate directory for the public site.")
    out.mkdir(parents=True, exist_ok=True)
    src = (ROOT / "explorer/index.html").read_text()

    def edit(a, b):
        nonlocal src
        assert src.count(a) == 1, a
        src = src.replace(a, b)

    (out / ".nojekyll").touch()
    shutil.copyfile(ROOT / "paper/smith.pdf", out / "smith.pdf")
    shutil.copyfile(atlas, out / "graph.html")
    tabs, sections = zip(*(film_files(out, *film) for film in FILMS))
    edit("</style>", (HERE / "screen.css").read_text() + "\n</style>")
    edit(
        '<button id="reset">Reset example ↻</button>',
        """<div class="switch" aria-label="View" role="navigation">
 <a id="exploreNav" href="#explore" aria-current="page">Explorer</a>
 <a id="filmNav" href="#film">Films</a>
 <a href="graph.html">Graph map</a>
 <a href="smith.pdf" id="paper">Paper <small>PDF</small> ↗</a>
 <a href="https://github.com/jamesaisenberg/Smith_PPA_hard" id="repository" aria-label="GitHub repository">GitHub ↗</a>
 </div>""",
    )
    edit(
        '<p class="dek">',
        '<section id="explore" aria-label="Interactive construction">\n <p class="dek">',
    )
    edit(
        '<span id="position"></span>',
        '<div class="positionReset"><span id="position"></span><button id="reset">Reset example ↻</button></div>',
    )
    edit(
        " <details>",
        """ </section>
 <section id="film" aria-label="Narrated films" hidden>
  <div id="films" role="navigation" aria-label="Choose a film">"""
        + "\n".join(tabs)
        + """</div>
  """
        + "\n".join(sections)
        + """
  <div class="related"><a id="try" href="#stage-5">Explore rotation →</a><a href="graph.html">Inspect all 68,046,004 vertices →</a></div>
 </section>
 <details>""",
    )
    edit(
        "Standalone edition",
        '<a href="smith.pdf">Odd-degree SMITH is PPA-complete</a> &nbsp; · &nbsp; James Aisenberg',
    )
    edit(
        "$('where').textContent=where;",
        """const [article,film]=where.split('  /  ');
 const chapterLink=document.createElement('a');
 chapterLink.href='#film-'+parseInt(film.slice(5),10);
 chapterLink.textContent='▶  '+film;
 $('where').replaceChildren(article+' / ',chapterLink);""",
    )
    edit(
        "</script>\n</html>",
        "</script>\n<script>\n"
        + (HERE / "player.js").read_text()
        + "\n</script>\n</html>",
    )
    (out / "index.html").write_text(src)
    print(
        "Built",
        out,
        "with",
        len(sections),
        "films and",
        src.count('data-chapter="'),
        "chapters.",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Separate output directory")
    parser.add_argument(
        "atlas", type=Path, help="Prebuilt offline Explore.html for the full graph"
    )
    args = parser.parse_args()
    build(args.output, args.atlas)
