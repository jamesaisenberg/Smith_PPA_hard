# Odd-degree SMITH is PPA-complete

[Read the paper](smith.pdf) · [LaTeX](smith.tex) · [Bibliography](references.bib) · [Source notes](../checks/citations/README.md)

The paper proves PPA-completeness of odd-degree SMITH. Section 1.3 describes the Lean formalization of both directions and links to the repository and project website.

From this directory, with pdfLaTeX, BibTeX, Poppler and Python 3.10 or later, run

```sh
bash build.sh
python3 -B ../checks/citations/check.py
python3 -B package.py
```

The build uses Latin Modern, TikZ and the packages listed in the preamble. The second command checks citation keys, bibliography numbers, source lines and printed pages. The last creates a local `smith-hexagon.zip` with one self-contained TeX file, compiles it in an empty directory and compares its extracted PDF text with the regular build. It does not submit anything.
