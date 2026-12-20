# Manuscript

[Read the PDF](smith.pdf) or edit [smith.tex](smith.tex) and [references.bib](references.bib). The figures are native TikZ. No external figures, network access, custom fonts or shell escape are required.

With Python 3.10+, TeX Live including pdfLaTeX, BibTeX, Latin Modern, TikZ, fancyvrb, xurl, microtype and the standard AMS packages, and Poppler's pdftotext, run `sh build.sh` in this directory. The script checks the LaTeX log, builds `smith.pdf` and writes `smith-hexagon.zip`. The latter has a single `smith.tex` with the formatted bibliography included. The script unpacks and compiles it in a temporary directory and compares the extracted PDF text against the regular build.

The sources omit author, affiliation and acknowledgments. The [Hexagon submission instructions](https://hexagonmath.org/about) specify pdfLaTeX, contributor details and a license choice at deposit. This build only prepares the manuscript files.
