# GitHub Pages

[The site](https://jamesaisenberg.github.io/Smith_PPA_hard/) is served from the root of `codex/pages`. Build from a clean, committed checkout of the source branch. The project path is `/Smith_PPA_hard/`. The page links to the source revision recorded in `revision.txt`.

## Reproduce this edition

Use Git, Python 3.10+, ffprobe, Node.js, Playwright and Chrome with H.264/AAC support. The earlier site is read from the pinned Pages commit `8ed3f2bd7f14f61bcc6b5a6ccf7353d77ec6672d`. A full clone includes it. In a shallow clone, fetch the Pages history first.

Provide the two MP4s and the short zoom clip in a directory named by `MEDIA`. They can be taken from the [published film folder](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/codex/pages/film) or extracted from a local checkout of the Pages branch. [SHA256SUMS](../film/SHA256SUMS) identifies this release’s files. From the source root run

```sh
python3 -B pages/build.py site/Smith_PPA_hard --media "$MEDIA"
python3 -B checks/agreement.py --media site/Smith_PPA_hard
(cd site/Smith_PPA_hard && sha256sum -c SHA256SUMS)
```

Use an empty output directory. The builder copies a fixed list of files, writes the Lean archive from tracked sources, and builds the chapter links from the embedded MP4 chapters. To publish newly rendered films, update the media hashes and corresponding scripts, captions, transcripts and posters in the source commit.

Serve the directory `site` with HTTP byte-range support and JavaScript MIME types. With Playwright available to Node, set `SMITH_CHROME` to your Chrome executable and run

```sh
node pages/check.cjs http://127.0.0.1:8080/Smith_PPA_hard/
```

Omit the URL to check the public site. The test exercises both films and sentence players, the six construction stages, all four tour choices, the ring zoom and archived links. The current films use `#proof-N` and `#example-N` chapter links. Earlier numbered links lead to the archived films. The old graph map and third film remain available, labeled as earlier work. The worked example’s seventh chapter contains the new zoom.
