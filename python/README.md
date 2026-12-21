# From circuit LEAF to odd-degree SMITH

Use Python 3.10 or later with assertions enabled. All compiler modules are in this directory and use only the standard library. From this directory run

```sh
python3 -B construction.py one-edge.json --summary-only
python3 -B construction.py one-edge.json --variant ordinary --candidate ../explorer/tour-01.txt
bash check.sh
```

The first command reports the assembled sizes. The second validates the supplied cycle, checks a second cycle against the graph stream and returns leaf 1. The third runs circuit, matching, graph and command-line tests. [Results](../checks/python.log) and [Lean comparisons](../checks/README.md) are available.

## Input circuits

[one-edge.json](one-edge.json) is the example in the article. The width counts input bits. The first circuit prints true and the empty output list of the second pads to false. For each name, confirm mutual proposals, discard loops and count duplicate neighbors once. The start is the all-zero name.

* With `"format": "circuit-code"` use zero-based wire numbers. A gate is `[operation, arguments]`. Use `"true"`, `"false"`, `"not"`, `"and"` or `"or"`. Arguments and output indices are natural numbers. Append one wire per gate. A missing argument or out-of-range wire is false. Ignore arguments beyond the arity. Pad or truncate outputs to the input width. [circuit_code.py](circuit_code.py) translates this representation.
* With `"format": "signed-and"` or the format omitted, input wires begin at 1. Each gate is a pair of signed literals whose conjunction is appended as one wire. A negative number complements the corresponding input or earlier gate, and JSON booleans denote constants. Supply exactly `width` outputs. The same example is `{"width":1,"neighbors":[{"outputs":[true]},{"outputs":[false]}]}`.

For the already-solved case where zero has even degree, [darts.py](darts.py) substitutes the fixed one-bit edge in `LeafSource.lean`. Its two proposals are 0 then 1. Decode to the original zero name, including the empty string for width zero. The running example uses the opposite proposal order and starts with a leaf.

## Build and verify tours

```sh
python3 -B construction.py one-edge.json --variant ordinary --example-leaf 1
```

The example supplies the second leaf explicitly for round-trip testing. Without that option a custom input requires only the start. The builder does not search for another leaf. Use `--variant marked` for the intermediate graph whose solutions must use the marked edge.

To export an instance and then check a returned cycle, use a new directory and one variant.

```sh
python3 -B construction.py one-edge.json --variant ordinary --example-leaf 1 --write-dir sample
python3 -B construction.py one-edge.json --variant ordinary --candidate sample/alternative.txt.gz
```

The first line of `graph.txt.gz` gives vertex and edge counts. Each subsequent line gives one edge with its smaller endpoint first. The tour files start with the vertex count and then give one vertex per line, omitting the return to the start. The checker also accepts the bare lists from the explorer in text or gzip format. It rejects a rotation or reversal of the supplied tour. If the input was already solved, `--example-leaf` refers to the substituted edge and the reported answer is the original all-zero word.

## Source map

* [darts.py](darts.py) constructs the two lookup circuits, the tape and the leaf assignments. [records.py](records.py) supplies the signed gates.
* [selector.py](selector.py) assembles the 26-contact blocks and their visits. [joint.py](joint.py) builds a ring with 34 base positions and eight more per additional read.
* [compact_graph.py](compact_graph.py) joins the root and storage, including the read shared by Y and X. [path_graph.py](path_graph.py) lays out the graph and walks tours. [wiring.py](wiring.py) checks the stream and reads the phases.
* [check_compact.py](check_compact.py) tests incidences and open centers. [check_shared.py](check_shared.py) tests the assembled ring for y. A [separate finite obstruction](obstruction.md) concerns a restricted alternative to sharing.

Packed arrays and the in-memory schedule limit practical input sizes. The linear graph bound is in the tape length. The one-edge figures describe this Python implementation. The Lean proof uses a uniform circuit construction with its own gate ordering.
