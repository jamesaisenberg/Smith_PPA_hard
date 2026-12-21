#!/bin/bash
set -euo pipefail
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1797811200}"
export FORCE_SOURCE_DATE=1
cd "$(dirname "$0")"
build_smith_paper(){
 pdflatex -interaction=nonstopmode -halt-on-error smith.tex > build.log || { tail -25 build.log; return 1; }
}
build_smith_paper
bibtex smith > bibtex.log
build_smith_paper
build_smith_paper
grep -E 'Overfull|undefined|Warning|Output written' build.log || true
