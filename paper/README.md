# Manuscript

[Read the PDF](smith.pdf) or edit [smith.tex](smith.tex) and [references.bib](references.bib). The figures are native TikZ. No external figures, network access, custom fonts or shell escape are required.

Run `sh build.sh` in this directory from a checkout of the full project. The build needs Python 3.10+, Poppler's pdftotext and TeX Live with pdfLaTeX, BibTeX, Latin Modern, TikZ, fancyvrb, xurl, microtype, needspace, tabularx, booktabs, caption and the standard AMS packages.

The script first runs [check.py](check.py). It compares the printed theorem and 60 cuts with the Lean source, reads both wiring tables, checks the worked selector trace and the obstruction on eight terminals, and reconstructs the selector starting from the 16-cycle in Appendix A. It checks two successive additional reads. These finite checks complement the general proofs. They can also be run separately with `python3 -B check.py` without installing Lean or TeX.

The build checks the LaTeX log, produces `smith.pdf` and writes `smith-hexagon.zip`. This archive contains a single `smith.tex` with the formatted bibliography included. The script unpacks and compiles it in isolation and compares the extracted PDF text against the regular build.

Run `python3 -B artifact.py` to recreate the companion proof archive and check its SHA-256 digest against Appendix C. The archive contains the Lean project, the Python implementation and the recorded checks needed for the one-edge example. This step is independent of the TeX build.

The manuscript lists James Aisenberg as the sole author and includes an AI disclosure before Section 1.1. The [Hexagon submission instructions](https://hexagonmath.org/about) specify pdfLaTeX, contributor details and a license choice at deposit. This build only prepares the manuscript files.
