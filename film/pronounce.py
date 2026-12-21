"""Give mathematical speech explicit stress while leaving the captions readable."""

import re

# English letter names in the model's IPA alphabet. A vowel must remain
# stressed even in the middle of a spelled word.
LETTERS = dict(
    zip(
        "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
        (
            "ˈeɪ",
            "bˈiː",
            "sˈiː",
            "dˈiː",
            "ˈiː",
            "ˈɛf",
            "dʒˈiː",
            "ˈeɪtʃ",
            "ˈaɪ",
            "dʒˈeɪ",
            "kˈeɪ",
            "ˈɛl",
            "ˈɛm",
            "ˈɛn",
            "ˈoʊ",
            "pˈiː",
            "kjˈuː",
            "ˈɑːɹ",
            "ˈɛs",
            "tˈiː",
            "jˈuː",
            "vˈiː",
            "dˈʌbəljˌuː",
            "ˈɛks",
            "wˈaɪ",
            "zˈiː",
        ),
        strict=True,
    )
)

# "Record" is a noun in the exposition. "Read" is always in the present.
WORDS = {
    "PPA": "pˌiː pˌiː ˈeɪ",
    "Papadimitriou": "pˌɑːpədɪmˈiːtɹiuː",
    "Hamiltonian": "hˌæmɪltˈoʊniən",
    "NOR": "nˈɔːɹ",
    "AND": "ˈænd",
    "NOT": "nˈɑːt",
    "OR": "ˈɔːɹ",
    "LEAF": "lˈiːf",
    "SMITH": "smˈɪθ",
    "Lean": "lˈiːn",
    "copies": "kˈɑːpiːz",
    "copy": "kˈɑːpiː",
    "Thomason": "tˈɑːməsən",
    "vertices": "vˈɜːɹtɪsiːz",
    "record": "ɹˈɛkɚd",
    "records": "ɹˈɛkɚdz",
    "read": "ɹˈiːd",
    "reads": "ɹˈiːdz",
    "predicate": "pɹˈɛdɪkət",
    "predicates": "pɹˈɛdɪkəts",
    "permits": "pɚmˈɪts",
    "present": "pɹˈɛzənt",
    "Leder": "lˈeɪdɚ",
    "zero": "zˈiəɹoʊ",
    "one": "wˈʌn",
    "nineteen": "naɪntˈiːn",
    "thirteen": "θɜːɹtˈiːn",
    "exclusive or": "ɛksklˈuːsɪv ˈɔːɹ",
}
SYMBOLS = re.compile(r"\b(?:exclusive or|[A-Za-z]+)\b")


def spell(abbreviation):
    codes = [LETTERS[x] for x in abbreviation]
    for i in range(len(codes) - 1):
        if abbreviation[i] != "A":
            codes[i] = codes[i].replace("ˈ", "ˌ")
    return " ".join(codes)


def phones(sentence, tokenizer):
    """Phonemize the whole sentence with slots for unambiguous letter names.

    A sentence-initial A is usually an article in this script. Inside a sentence
    uppercase A names a variable. Lowercase a is an article except in the
    wire example, where 'vertex a' names one endpoint.
    """
    insert = []

    def mark(match):
        word = match[0]
        if match.start() and match.string[match.start()-1] in ("'","’"): return word
        if word in WORDS:
            ipa = WORDS[word]
        elif word.lower() in WORDS:
            ipa = WORDS[word.lower()]
        elif word.isupper() and len(word) > 1:
            ipa = spell(word)
        elif word in ("A", "a"):
            flag = word == "A" and (
                match.start() != 0
                or sentence.startswith(("A equals ", "A is ", "A and ", "A holds"))
            )
            vertex = sentence[: match.start()].endswith("vertex ")
            if not (flag or vertex):
                return word
            ipa = LETTERS["A"]
        elif len(word) == 1 and word not in ("I", "a", "A"):
            ipa = LETTERS[word.upper()]
        else:
            return word
        insert.append(ipa)
        return "Zulu"

    masked = SYMBOLS.sub(mark, sentence.replace("-", " "))
    spoken = tokenizer.phonemize(masked)
    pieces = spoken.split("zˈuːluː")
    assert len(pieces) == len(insert) + 1, (sentence, spoken)
    result = pieces[0] + "".join(v + p for v, p in zip(insert, pieces[1:]))
    assert result == tokenizer.known(result)
    return result


def check_pronunciation(tokenizer):
    """Catch the weak vowel in a letter name before building the narration."""
    assert "kˈɑːpiːz" in phones("Two copies.", tokenizer)
    assert phones("A equals one.", tokenizer).startswith("ˈeɪ ")
    assert not phones("A leaf.", tokenizer).startswith("ˈeɪ ")
    assert "ˈeɪ" in phones("The flag A is set.", tokenizer)
    assert "ˈeɪ" in phones("Take vertex a.", tokenizer)
    assert "pˌiː pˌiː ˈeɪ" in phones("Complete for PPA.", tokenizer)
    assert "lˈiːn" in phones("Lean four.", tokenizer)
    assert "ˈeɪ ænd tˈiː" in phones("A and T.", tokenizer)
    assert "ˈeɪ dˈiː" in phones("The letters CAD.", tokenizer)


def performance(groups, tokenizer):
    """Join thought groups. Tildes add IPA commas. Maintain the primary
    accent at a focus and soften competing accents on common light words.
    """
    from script import plain

    blocks = []
    for i, group in enumerate(groups):
        if i % 2:
            blocks.append(", " if group == "~" else " ")
            continue
        parts = group.split("*")
        assert len(parts) % 2 == 1
        sound = ""
        for j, part in enumerate(parts):
            raw = plain(part)
            if not any(c.isalnum() for c in raw):
                sound += raw
                continue
            ipa = phones(raw.strip(), tokenizer)
            if raw.strip() in ("A", "A.", "A,") and (j or i):
                ipa = LETTERS["A"] + raw.strip()[1:]
            if j % 2:
                if "ˈ" not in ipa:
                    ipa = ipa.replace("ˌ", "ˈ", 1)
            elif len(parts) > 1:
                ipa = " ".join(
                    word.replace("ˈ", "ˌ") if word in LIGHT else word
                    for word in ipa.split(" ")
                )
            sound += " " * raw.startswith(" ") + ipa + " " * raw.endswith(" ")
        blocks.append(sound)
    result = " ".join("".join(blocks).split())
    assert result == tokenizer.known(result), result
    return result


LIGHT = set(
    "kˈæn wˈɪl ɡˈɛt dˈuː wˈiː hˈæv ɪˈz nˈaʊ ʌv ðˈɪs ðˈæt ɪˈt fˈɔːɹ ðˈɛn".split()
)
