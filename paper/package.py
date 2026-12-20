"""Generate one pdfLaTeX file with embedded references, then compile in isolation."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile

paper = Path(__file__).resolve().parent
tex = (paper / "smith.tex").read_text()
bib = (paper / "smith.bbl").read_text()
marker = "\\bibliographystyle{plain}\n\\bibliography{references}"
assert tex.count(marker) == 1 and bib.startswith("\\begin{thebibliography}")
archive = paper / "smith-hexagon.zip"
with ZipFile(archive, "w", compression=ZIP_DEFLATED) as z:
    z.writestr("smith.tex", tex.replace(marker, bib.rstrip()))
with TemporaryDirectory() as directory:
    with ZipFile(archive) as z:
        z.extract("smith.tex", directory)
    for _ in range(2):
        subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "smith.tex"],
            cwd=directory,
            stdout=subprocess.DEVNULL,
            check=True,
        )
    log = (Path(directory) / "smith.log").read_text()
    assert not any(x in log for x in ["Warning:", "Overfull", "undefined references"])
    print(next(x for x in log.splitlines() if "Output written" in x))

    # This also catches dropped references or unintentional changes to figure text.
    def extract(pdf):
        return subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"])

    assert extract(paper / "smith.pdf") == extract(Path(directory) / "smith.pdf")
    print("Verified the extracted single-file archive and identical PDF text.")
