# Python construction

Python 3.10+ and the standard library suffice. Run from this directory with assertions enabled.

```sh
python3 -B check.py
python3 -B construction.py one-edge.json --summary-only
python3 -B full_check.py
```

The first command tests the matching tables, both circuit formats, the normalization branch, all eight incidences, event boundaries, the ten-position ring and the rotation example. The second allocates packed wiring and reports sizes. The third is a much larger test that streams the graph and checks the two marked tours and the four doubled tours. It shifts the starting point of one answer. The [recorded run](../checks/full.txt) took under five minutes with about 268 MiB peak resident memory. Machine and Python versions affect these measurements.

## Input circuits

[one-edge.json](one-edge.json) is the example in the article. The width counts input bits. The first circuit prints true and the empty output list of the second pads to false. For each name, confirm mutual proposals, discard loops and count duplicate neighbors once. The start is the all-zero name.

* With `"format": "circuit-code"` use zero-based wire numbers. A gate is `[operation, arguments]`. Use `"true"`, `"false"`, `"not"`, `"and"` or `"or"`. Arguments and output indices are natural numbers. Append one wire per gate. A missing argument or out-of-range wire is false. Ignore arguments beyond the arity. Pad or truncate outputs to the input width. [circuit_code.py](circuit_code.py) translates this representation.
* With `"format": "signed-and"` or the format omitted, input wires begin at 1. Each gate is a pair of signed literals whose conjunction is appended as one wire. A negative number complements the corresponding input or earlier gate, and JSON booleans denote constants. Supply exactly `width` outputs. The same example is `{"width":1,"neighbors":[{"outputs":[true]},{"outputs":[false]}]}`.

For the already-solved case where zero has even degree, [records.py](records.py) substitutes the fixed one-bit edge in `LeafSource.lean`. Its two proposals are 0 then 1. Decode to the original zero name, including the empty string for width zero. The running example uses the opposite proposal order and starts with a leaf.

## Build and verify tours

```sh
python3 -B construction.py one-edge.json --variant ordinary --example-leaf 1
```

The example supplies the second leaf explicitly for round-trip testing. Without that option a custom input requires only the start. The builder does not search for another leaf. Use `--variant marked` for the intermediate graph whose solutions must use the marked edge.

To export a graph, add `--write-dir NEW_DIRECTORY` with exactly one variant. Even the one-bit case writes tens of millions of lines. The directory must be new. `graph.txt.gz` starts with the vertex and edge counts, then one increasing endpoint pair per line. Labels start at zero. Each tour begins with the number of vertices, followed by one label per line without repeating the start. Use `--candidate FILE` with the same input and variant to validate and decode a text or gzip tour.

The builder uses 32-bit packed arrays and in-memory tables for the program. Its feasible input size is limited. A polynomial bound on output size does not make larger examples inexpensive. [example.py](example.py) builds the small shared JSON file without exporting the graph. It keeps logical wire order distinct from child order, which places the selector bit last.
