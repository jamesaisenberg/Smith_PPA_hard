# Odd-degree SMITH is PPA-complete

[Read the paper](smith.pdf) · [LaTeX](smith.tex) · [Bibliography](references.bib) · [Source notes](../checks/citations/README.md)

This is the simplified construction with a formalization of both directions. The [first version on Hexagon](https://hexagonmath.org/2612.05090v1) describes the earlier construction. The historical reference in the bibliography points to that version of the code. Section 1.3 links to the current repository and website.

From this directory, with pdfLaTeX, BibTeX, Poppler and Python 3.10 or later, run

```sh
bash build.sh
python3 -B ../checks/citations/check.py
python3 -B package.py
```

The build uses Latin Modern, TikZ and the packages listed in the preamble. The second command checks citation keys, bibliography numbers, source lines and printed pages. The last creates a local `smith-hexagon.zip` with one self-contained TeX file, compiles it in an empty directory and compares its extracted PDF text with the regular build. It does not submit anything.
