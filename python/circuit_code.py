"""Translate the zero-based CircuitCode convention to signed AND literals."""


def translate(description, width):
    """Compile raw gates. Missing arguments and out-of-range wires denote false."""
    wires = list(range(1, width + 1))
    gates = []

    def get(i):
        if type(i) is not int or i < 0:
            raise ValueError("expected a natural number as a wire index")
        return wires[i] if i < len(wires) else False

    def complement(x):
        return not x if type(x) is bool else -x

    def both(a, b):
        gates.append([a, b])
        return width + len(gates)

    for op, args in description.get("gates", []):
        x, y = ([get(i) for i in args[:2]] + [False, False])[:2]
        if op == "true":
            value = True
        elif op == "false":
            value = False
        elif op == "not":
            value = complement(x)
        elif op == "and":
            value = both(x, y)
        elif op == "or":
            value = complement(both(complement(x), complement(y)))
        else:
            raise ValueError("unknown circuit operation")
        wires.append(value)
    outputs = [get(i) for i in description.get("outputs", [])[:width]]
    return dict(gates=gates, outputs=outputs + [False] * (width - len(outputs)))
