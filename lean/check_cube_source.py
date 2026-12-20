"""Check the selected Lean declarations against the pinned upstream archive."""
from hashlib import sha256
from pathlib import Path
import re
import sys
from zipfile import ZipFile

PIN = "c690563a9e6a257decb48747f00d73f449c65597a51c30da46b7f7268b34e78d"
LOCAL = Path(__file__).resolve().parent / "SmithOdd"


def port(text):
    return text.replace("Turing.MultiTapeTM.encPair", "Turing.MultiTapeTM.encProd")


def body(text):
    return text.split("namespace UL\n", 1)[1]


def declarations(text):
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return [line for line in stripped.splitlines() if line.strip()]


def main(archive):
    if sha256(archive.read_bytes()).hexdigest() != PIN:
        raise ValueError("Expected the upstream zip at 2274d68e74eb26163e12b303d91985d1b653106c")
    with ZipFile(archive) as src:
        def read(path):
            return src.read("QuadraticChevalley/UL/" + path).decode()

        leaf = read("Def/def_3_0.lean").splitlines()
        cube = body(read("Def/def_4_0.lean"))
        stmt = body(read("Stmt/lem_4_1.lean"))

    parts = [(317, 323), (349, 369), (386, 416), (525, 530), (635, 648)]
    selection = "\n".join(line for first, last in parts for line in leaf[first - 1:last])
    expected = port(selection + "\n" + cube).replace(
        "true_and, and_true] at hEq", "true_and] at hEq", 1)
    actual = body((LOCAL / "ChevalleyDefs.lean").read_text())
    if declarations(actual) != declarations(expected):
        raise ValueError("Definitions differ from selected declarations")
    if body((LOCAL / "ChevalleyStatement.lean").read_text()) != port(stmt):
        raise ValueError("Lemma 4.1 statement differs")
    print("Matched archive SHA-256, selected UL definitions and full Lemma 4.1 statement.")
    print("Allowed edits are described in ColoredCube.md.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
