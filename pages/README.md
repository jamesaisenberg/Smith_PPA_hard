# Public site

[GitHub Pages](https://jamesaisenberg.github.io/Smith_PPA_hard/) serves the root of the separate branch named codex/pages. The landing page joins the construction explorer, the paper and the three films. Each film has chapter links, a poster, an English WebVTT track and an MP4 download. The full graph viewer is a separate page so its 27 MiB of data load only on request.

## Build

Start in the repository root with the [paper](../paper/README.md), the [three MP4 files](../film/README.md) and the [full graph viewer](../film/atlas/README.md) built. Install FFmpeg and ffprobe. The output must be a separate directory. A fresh empty directory works for previewing the site.

~~~sh
python3 -B explorer/build.py
python3 -B checks/agreement.py
python3 -B pages/build.py ../public-site film/build-atlas/data/Explore.html
python3 -m http.server --bind 127.0.0.1 --directory ../public-site 8080
~~~

In another terminal, with Node.js, Playwright and Chromium installed, run the following from the repository root. Set SMITH_CHROME to a local Chrome executable to override the Playwright default.

~~~sh
node pages/check.cjs http://127.0.0.1:8080/
~~~

The test checks chapter navigation, caption counts, seeking and playback, mobile and desktop layouts, the PDF response and the full graph inspector. Without an argument it checks the public site. The builder copies only the paper PDF, graph viewer and film assets and generates the public home page. Keep the working sources and test fixtures on the main branch.
