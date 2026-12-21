"""Compare the two statement excerpts with the pinned Challenge.lean.

Pass the source file as an optional argument to verify the reference digests
and compare the texts directly. This is a text comparison, separate from Lean.
"""
import argparse
from hashlib import sha256
from pathlib import Path

REV = '3760210dac31da73c08c032327bc171448562a6c'
REFERENCE = '8b3521a22464efa72906970fd583820e741428304d4c598a0416fb549e669136'
DIGESTS = (
    '3641d38b1a939a9e6e277e870a1fe2788481b605760c07cc81c107a9de5e6341',
    'c9428b208c62a8b5bd3e7ee709c38fe699490c3ea8b23b25f54abddec794e914',
)


def fragments(text, end):
    definitions = text[text.index('namespace SmithReduction'):text.index(end)].strip()
    i = text.index('theorem leaf_to_odd_smith')
    return definitions, text[i:text.index(':= by', i) + len(':= by')]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('challenge', type=Path, nargs='?')
    args = parser.parse_args()
    current = Path(__file__).resolve().parents[1] / 'RawStatement.lean'
    pieces = fragments(current.read_text(encoding='utf8'), '/-! ## Agreement with the development')
    print('Reference revision', REV)
    if args.challenge is not None:
        text = args.challenge.read_text(encoding='utf8')
        if sha256(text.encode()).hexdigest() != REFERENCE:
            raise SystemExit('Challenge.lean differs from the pinned reference file')
        if pieces != fragments(text, '/-- One pair of polynomial'):
            raise SystemExit('statement excerpts differ')
        print('Direct comparison passed for both excerpts.')
    for label, piece, expected in zip(('definitions', 'theorem type'), pieces, DIGESTS):
        digest = sha256(piece.encode()).hexdigest()
        if digest != expected:
            raise SystemExit(f'{label} differ from the pinned text')
        print(label, digest, 'OK')


if __name__ == '__main__':
    main()
