# Verification notes

The formal result concerns the existence and correctness of uniform polynomial-time maps. Performance numbers for the demonstration describe the Python implementation on a particular input.

## Reproduce the checks

From the repository root, run `python3 -B python/check.py` and `python3 -B checks/agreement.py`. The second compares recorded Lean and Python results with sources and generated artifacts. It does not rerun the kernel or generate the large graph. A local MP4, if present, is inspected with ffprobe and FFmpeg.

| Evidence | Scope | Reproduction |
|---|---|---|
| [Lean declarations and axioms](lean.txt) | Graph promise, solution predicate, maps on all inputs and tours, six axiom lists | [Lean instructions](../lean/README.md) |
| [Kernel replay](kernel.txt) | 229 modules under SmithOdd plus the umbrella import | `cd lean && lake env leanchecker --verbose SmithOdd` |
| [Example](../lean/Example.lean) | Both directions of each incidence, left flags, width zero | `cd lean && lake env lean -DautoImplicit=false Example.lean` |
| [Colored-cube source comparison](../lean/ColoredCube.md) | Pinned archive digest, ported declarations, statement of Lemma 4.1 | Run the linked comparison script with the upstream archive |
| [Local tables and examples](quick.txt) | Finite traces, two input formats, gate updates, decoder and K4 | `python3 -B python/check.py` |
| [Statement checks](../supplements/smith-statement/README.md) | Lean definition tests, dependency inventory and the CSLib Frontier appendix | Run the guide’s commands after building the project |
| [Lean and Python comparison](../supplements/smith-test-audit/README.md) | Normalization, lookups, wire lists and K₄ on common inputs | `python3 -B supplements/smith-test-audit/compare.py` |
| [Article checks](../paper/check.py) | Theorem statement, cut certificates, selector trace, eight-terminal obstruction and selector construction | `python3 -B paper/check.py` |
| [Shared data](example.json) | Concrete example used by the films and explorer | `python3 -B python/example.py` |
| [Large graph](full.txt) | Two marked tours, four doubled tours, streamed degrees and edges, alternative decoding, cyclic shift on 10 | `python3 -B python/full_check.py` |
| [Film](film.txt) | Format, duration, chapters, complete audio/video decode and digests for all three films | [Film instructions](../film/README.md) |
| [Browser checks](../explorer/check.cjs) | Offline Chromium at widths 1360 and 390, option table, pairing controls, all ten ring comparisons, both exteriors for 30 holes, four splices and K4 | [Explorer instructions](../explorer/README.md) |

The Lean project was rebuilt from its source modules with cached external dependencies. The six exported results report only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay covers the project's modules. The upstream dependencies are pinned in the manifest. The supplementary archive comparison matched the selected definitions and statement with the edits documented in the Lean guide.

## Cross-checks and reviews

Four completed read-only Fable reviews used Claude Code with the Fable 5.2 model and extra-high effort. They were editorial and technical checks of selected source files. The computations and kernel checks were run separately.

1. **Scope and example.** The review distinguished the formal hardness theorem from the membership argument, and the two adjacent equal-degree vertices from a cubic guarantee. The release uses the undirected LEAF program throughout, explains the already-solved case and checks all three alternatives to 00.
2. **Proof and implementation.** The review compared the masks, event order, program allocation, visits, child wiring, bit order and decoder in the paper, selected Lean files and Python. File names and links were aligned. The finite-table checker also tests an alternative cell orientation, explicitly identified as unused by the construction.
3. **Film.** The review caught a wrong path label for signal 1 and a mistaken description of selection at positions 4 and 6. The corrected path is 1–4–5–2–3–6. At position 4 selection replaces color 0 by 2. At position 6 it admits 0 and 2 together. The schematic splice now forms one tour. The revised narration also distinguishes the hub's start neighbor, the name prefix and the clock incidences. The audit now prints the input promise, and the large graph report states the degree checks explicitly.
4. **Explorer.** The focused review checked the selector formula, the records at 4–5, both exteriors and the decoding text against Lean example rows and article excerpts. The explicit guard J is retained so the diagram follows the article even where it is redundant. Separate tests check the numerical data and the ten-position ring added to the explorer.

The example contains all four doubled tours by the article's bijection. The Python checker constructs and verifies these tours using supplied leaves. It does not enumerate Hamiltonian cycles or prove that there are no others. The executable and the media have no claimed formal refinement proof.
