#!/bin/sh
# Build the article and the single-source archive. Both use pdfLaTeX.
set -eu
cd "$(dirname "$0")"
python3 -B check.py
tex() {
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error smith.tex > smith.print || {
    tail -30 smith.print
    exit 1
  }
}
tex
bibtex smith
tex
tex
if grep -E 'Overfull|LaTeX Warning|Citation .*undefined|undefined references' smith.log; then
  exit 1
fi
python3 package.py
