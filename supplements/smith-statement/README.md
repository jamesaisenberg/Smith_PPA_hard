# Odd-degree SMITH in Lean

Start with the [22-page guide](smith-statement.pdf) or its [editable Markdown version](Guide.md). Page 1 states the main theorem. The diagram on page 7 tests both ways an answer can treat an edge of the input cycle. Pages 8–13 cover the four abstract hardness statements and their additional definitions. Page 14 gives a second Lean statement using the raw lists of vertices and edges.

Pages 16–22 form the **CSLib Frontier appendix**. Each underlined indigo name in the Lean code links to its library entry. Each “Used in” label links back to a project declaration. The appendix covers all 13 distinct directly referenced declarations owned by modules beginning with `CslibFrontier.`, including the generated vertex projection and the implicit adjacency instance. No further dependencies are expanded. The four `Cslib.Encoding` names in the inventory belong to the separate CSLib package.

The excerpts come from [CSLib Frontier at 7c25159](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf). Copyright © 2026 Samuel Schlesinger. The TFNP file also credits Christian Reitwiessner. See the upstream [Apache 2.0 license](CSLib-Frontier-LICENSE.txt) and [notices](CSLib-Frontier-NOTICE.txt). [Frontier.lean](Frontier.lean) checks the same declarations and prints the generated projection. Its [Lean output](frontier-types.txt) is included.

The guide follows [Smith_PPA_hard at 0293672](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/02936726604a4c24525a723d0c7a179fa1299449/lean). The project links require access to the private repository. All five theorem headers and all 16 definition bodies are included locally. The headers omit the proof assignment. Short names are interpreted in their original namespaces and imports. The snippets are for reading. Run the companion files below to check them in context.

## Review the coverage

* [Inventory](Inventory.md) gives the two breadth-first traversals and every imported stopping point. A and B are separate searches. Depth means the smallest number of project-reference steps from the roots of the current search. Numbered entries in B omit definitions already explained in A.
* [Dependencies.lean](Dependencies.lean) enumerates constants from the elaborated types of the roots and the types and values of definitions. It identifies an internal constant by the module that owns it. It records first references in each declaration once, including implicit arguments. Its [raw output](dependencies.jsonl) has one JSON object per visit. The same name may occur in both searches.
* The scope is the statement of the result, including definitions hidden by notation or inference. Intermediate gadgets and lemmas appearing only in the proofs lie outside this scope. The two generated injectivity proofs are included in the inventory and described together on page 11.
* The [Lean and Python audit](../smith-test-audit/README.md) answers the separate question of executable agreement. Its driver and Lean program are independent of the statement traversal.

## Review the interpretation

[Checks.lean](Checks.lean) imports the project. It adds no axioms and does not alter any of the reviewed sources. All declarations live in `StatementChecks`.

| Guide | What to inspect in the companion |
| --- | --- |
| A0 | `explicit_statement` restates the promises, existence and universal decoder condition with raw graph data. It follows from A0. |
| A1 | `unique_iff` and `leaf_iff` use a unique distinct mutual neighbor and the rule at zero. The final examples include both an isolated zero and two other valid leaves. |
| A2, A4–A6 | `degree_eq`, `odd_iff`, `shape_iff` and `tour_iff` compare the project predicates with direct tests on the two graph lists. `evenPair` separates the shape promise from oddness. |
| A7–A8 | `edge_iff`, `different_iff`, `answer_iff` and `reversal` check the cyclic edge convention. The first two statements require lengths at least two. A tour has length at least three. |
| A3, A9, B3, B7 | `input_bits`, `raw_bits`, `restricted_bits` and `list_bits` check framing and proof erasure by definitional equality. The graph encoding itself is imported. |
| B0a–B0d, B1 | Four type-checking examples and `hardness_iff` expand the class quantifier and the search-reduction obligations. |
| B2, B4–B6 | A subtype equality and `restricted_iff`, `list_iff` and `block_iff` expose the answer rules. `lists_exact` and `witnesses` connect the two representations to ordinary tours. |

The file contains 16 executable `#guard` commands, proved examples and general lemmas. It checks both successes and rejections. The [recorded Lean output](checks.txt) lists the axioms of three results. The proofs use the project’s lemmas and library definitions. The independent step is specifying the mathematical tests directly and checking equivalence in Lean. This cannot certify that an informal choice such as which problem to study matches a reader’s intention.

[StatementReview.lean](StatementReview.lean) gives additional checks on the raw graph formulation, on tours that omit vertices and on decoding an out-of-range index. See the [additional axiom reports](StatementReview.txt) and the [project audit](../../lean/Audit.lean). A different edge set only counts for a Hamiltonian tour. In particular, a shorter cycle with a different edge set still fails the answer test.

## Reproduce

The reviewed repository uses Lean 4.37.0-rc2 and pinned package revisions. Point `guide` at this directory and start from the repository’s `lean` directory. The first build can take time and disk space. It can be skipped for a current build.

```sh
set -e
cd /absolute/path/to/Smith_PPA_hard/lean
guide="$PWD/../supplements/smith-statement"
export LEAN_NUM_THREADS=1
lake build SmithOdd
lake env lean -DautoImplicit=false "$guide/Checks.lean"
lake env lean -DautoImplicit=false "$guide/StatementReview.lean"
lake env lean -DautoImplicit=false "$guide/Frontier.lean"
results=$(mktemp)
lake env lean -DautoImplicit=false "$guide/Dependencies.lean" > "$results"
cmp "$results" "$guide/dependencies.jsonl"
```

An exact match produces no output from `cmp`. These supplemental checks run independently of `lean/check.sh`.

The external search definitions are in [Frontier’s TFNP file](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP.lean#L415-L428). [LEAF completeness](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Completeness.lean#L194) connects the explicit reduction to hardness. [The graph decoder](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L395-L400) and [the LEAF rule](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Principles.lean#L276-L302) are useful places to inspect the boundary.
