<a id="top-1"></a>

# Odd-degree SMITH in Lean

_A · Main theorem · PDF page 1_

<a id="def-A0"></a>

### A0 · The uniform reduction from LEAF

`SmithOdd.TwoHubs.all_instances_and_all_tours`  ·  [TwoHubs.lean  ·  116–123](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L116-L123)

```lean
theorem all_instances_and_all_tours :
    ∃ (build : Input → Instance) (decode : Input × List ℕ → List Bool),
      ComputableInPolyTime build encLeaf encSMITH ∧
      ComputableInPolyTime decode (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, Shape (build a).val.1) ∧
      (∀ a, ∃ p, Another (build a) p) ∧
      (∀ a p, IsTour (build a).val.1 p →
        tourEdges p ≠ tourEdges (build a).val.2 → Leaf a (decode (a,p)))
```

**Mathematics**<br>
There are two uniform polynomial-time functions F and D. For every circuit LEAF input a, write F(a) = (G, q). A tour p lists each vertex once around a Hamiltonian cycle. Write E(p) for its undirected edges, including the closing edge. The following hold for every a.

1. **The output meets the promises.** G presents a finite simple graph of odd degrees and q is a tour of that graph. Some adjacent u and v have equal degree. Every vertex other than u and v has degree three.

2. **An answer exists.** There is a tour p of G with E(p) ≠ E(q).

3. **Every answer works.** For every tour p of G with E(p) ≠ E(q), D(a, p) solves LEAF on a. The decoder must work whether or not the tour uses the edge joining u and v.

**What LEAF asks for**<br>
Two circuits on n-bit words describe a graph of degree at most two by mutual proposals. Return a nonzero word of degree one, or the zero word if its degree is even. [Page 3](#leaf-rule) spells out the rule, including the case n = 0.

**Reading the Lean**<br>
The initial `∃` chooses `build` and `decode` once, before any input is given. The type `Instance` already requires odd degrees and a supplied tour. The first two conjuncts bound the computations, then `Shape` adds the degree restriction. The line `∀ a, ∃ p` supplies existence. The final `∀ a p` puts the burden on the decoder for every valid answer, even one chosen adversarially. There is no requirement on what it returns for an invalid list.

> **Why this proves hardness**<br>
> LEAF is PPA-complete in the imported library. Composing a reduction to LEAF with these two maps gives a reduction to SMITH for every problem in PPA. The theorem does not impose a constant bound on the common degree or assert membership in PPA.

<a id="top-2"></a>

## How to follow the definitions

_A · Reading map · PDF page 2_

### Start with the types

Lean writes `f x y` for f applied to x and then y. In `decode (a,p)` there is one argument, the pair (a, p). Read `P ∧ Q` as both conditions, `P → Q` as an implication between propositions and `P ↔ Q` as equivalence. An arrow between data types describes a function.

| Lean | How to read it |
| --- | --- |
| `x.val` | Forget the proof attached to a value of a subtype. |
| `x.val.1`, `x.val.2` | Select the graph and the given list from the underlying pair. |
| `{x : T // P x}` | Values of type T together with a proof that P holds. |
| `α ↪ List Bool` | An injective encoding of objects of type α by finite bit strings. |
| `def`, `abbrev` | Both introduce definitions. Lean unfolds an abbreviation more readily. |
| `: Prop` | A mathematical condition. A proof establishes that it holds. |

### Breadth-first order

[Pass A](#def-A0) begins at the explicit reduction on [page 1](#top-1). [Pass B](#def-B0a) starts separately at the four named hardness statements on [pages 8](#top-8)–[9](#top-9). They package the reduction in the language of complexity classes. Following the type of [A0](#def-A0) alone would miss the project’s two bit-string answer relations.

| Pass | Depth | New material, in discovery order | Pages |
| --- | --- | --- | --- |
| [A](#def-A0) | 0 | [A0](#def-A0)    The explicit reduction | [1](#top-1) |
| [A](#def-A0) | 1 | [A1](#def-A1)–[A8](#def-A8)    Inputs, encodings, promises and tours | [3](#top-3)–[6](#top-6) |
| [A](#def-A0) | 2 | [A9](#def-A9)    Raw graph-and-tour encoding | [7](#top-7) |
| [B](#def-B0a) | 0 | [B0a](#def-B0a)–[B0d](#def-B0d)    Four hardness statements | [8](#top-8)–[9](#top-9) |
| [B](#def-B0a) | 1 | [B1](#def-B1)–[B5](#def-B5)    Hardness, restriction and list answers | [10](#top-10)–[12](#top-12) |
| [B](#def-B0a) | 2 | [B6](#def-B6)–[B7](#def-B7)    Block answers and list encoding | [12](#top-12)–[13](#top-13) |
| [B](#def-B0a) | 3 | [A8](#def-A8)    Already visited. No new definitions. | [6](#top-6) |

> **Following the links**<br>
> Teal underlines lead to SMITH definitions. Indigo underlines lead to the CSLib Frontier [appendix](#top-16) on [pages 16](#top-16)–[22](#top-22). Click a filename for the pinned source. The guide follows implicit references as well as visible names. It stops at the first imported declaration and omits theorem proofs.

<a id="top-3"></a>

## What goes in and what comes out

_A · Depth 1 · PDF page 3_

<a id="def-A1"></a>

### A1 · The LEAF input

`SmithOdd.Undirected.Input`  ·  [LeafSource.lean  ·  25](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/LeafSource.lean#L25)

```lean
abbrev Input := ℕ × CircuitCode × CircuitCode
```

**Mathematics**<br>
An input is a triple a = (n, C₁, C₂) consisting of a natural number and two circuit codes. Its implicit graph has all n-bit words as vertices. Distinct words u and v are adjacent exactly when a circuit at u proposes v and a circuit at v proposes u.

**Reading the Lean**<br>
`abbrev` gives this product a short name. Lean groups it as `ℕ × (CircuitCode × CircuitCode)`, so `a.1` is the width and `a.2.1` is the first circuit. The evaluator truncates long outputs and pads short ones with zeros to width n. Duplicate proposals give at most one neighbor, self-proposals give none, and a one-way proposal creates no edge. The type has no promise about zero.

<a id="leaf-rule"></a>

**What counts as a solution**<br>
Let z be the all-zero word. A word u must have length n. If u = z, accept it exactly when it has zero or two neighbors. If u ≠ z, accept it exactly when it has one neighbor. For example, if the only edge on two-bit words joins 10 to 11, then 00, 10 and 11 all work. At n = 0 the empty word works.

---

<a id="def-A2"></a>

### A2 · The SMITH input

`SmithOdd.Instance`  ·  [Problem.lean  ·  36](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L36)

```lean
abbrev Instance := {x : Graph × List ℕ // AllOdd x.1 ∧ IsTour x.1 x.2}
```

**Mathematics**<br>
An instance is a pair (G, q) in which every vertex of G has odd degree and q is a Hamiltonian tour of G. Equivalently, the input set is the subset of all graph–list pairs satisfying both conditions.

**Reading the Lean**<br>
In the subtype `{x : … // …}`, the variable x is still an ordinary pair, so `x.1` names G and `x.2` names q. After packaging, a value `y : Instance` has the data `y.val` and the proof `y.property`. Thus a function whose result type is `Instance` already guarantees both conditions. No separate implication in [A0](#def-A0) is needed.

> **The extra promise**<br>
> The subtype in [A2](#def-A2) says nothing about special vertices. In [A0](#def-A0) the separate assertion `Shape (build a).val.1` applies to the graph produced on every input. [B2](#def-B2) will incorporate it into the target type.

<a id="top-4"></a>

## Encoding and the two vertices

_A · Depth 1 · PDF page 4_

<a id="def-A3"></a>

### A3 · The instance encoding

`SmithOdd.encSMITH`  ·  [Problem.lean  ·  42–46](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L42-L46)

```lean
def encSMITH : Instance ↪ List Bool where
  toFun x := encRaw x.val
  inj' := by
    intro x y h
    exact Subtype.ext (encRaw.injective h)
```

**Mathematics**<br>
Write e for the encoding of raw graph–list pairs in [A9](#def-A9). For an instance with data (G, q) and validity proof h, the encoding is e(G, q). This is an injection on instances.

**Reading the Lean**<br>
`toFun` gives the function. The field `inj'` proves that equal outputs imply equal inputs. If two encodings agree, `encRaw.injective h` gives equality of the underlying pairs. Then `Subtype.ext` makes the instances equal. Two proofs of the same promise cannot distinguish two instances or add bits to the input.

**What equality means**<br>
The data are ordered lists. Reordering the edge declarations can change the encoding even if the resulting simple graph is unchanged. Injectivity here concerns equality of the stored data, including the supplied tour.

---

<a id="def-A4"></a>

### A4 · The degree restriction

`SmithOdd.TwoHubs.Shape`  ·  [TwoHubs.lean  ·  13–16](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L13-L16)

```lean
def Shape (G : Graph) : Prop :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = G.induced.degree v ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3
```

**Mathematics**<br>
For the simple graph on the declared labels V, there are u, v ∈ V with {u, v} an edge and d(u) = d(v). For every x ∈ V outside {u, v}, d(x) = 3.

**Reading the Lean**<br>
The membership proofs in `{x // x ∈ G.vertices}` keep u and v in V. Simple adjacency already implies u ≠ v. The two arrows after `∀ x` say that both inequalities must hold before the degree condition applies. The existential quantifier leaves the choice of the pair unspecified. The solver receives only the graph and the given tour.

> **Two useful boundary cases**<br>
> A cubic graph with an edge satisfies `Shape`. At the other extreme, the common degree need not even be odd in [A4](#def-A4) alone. In [A0](#def-A0), [A2](#def-A2) and [A5](#def-A5) enforce oddness, and a Hamiltonian tour forces degree at least two. The common degree is therefore odd and at least three.

<a id="top-5"></a>

## Which graph and which tour?

_A · Depth 1 · PDF page 5_

<a id="def-A5"></a>

### A5 · Every degree is odd

`SmithOdd.AllOdd`  ·  [Problem.lean  ·  32–33](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L32-L33)

```lean
def AllOdd (G : Graph) : Prop :=
  ∀ v : {v // v ∈ G.vertices}, Odd (G.induced.degree v)
```

**Mathematics**<br>
Let V be the set of distinct labels on the vertex list. For each v ∈ V, count the w ∈ V with w ≠ v and with (v, w) or (w, v) in the edge list. This count d(v) must equal 2k + 1 for some natural number k, possibly different at each v.

**Reading the Lean**<br>
`G.induced` restricts the simple graph to the declared labels. The subtype bundles a label with its membership proof. Repeating a vertex, repeating an edge or listing both directions gives no extra neighbor. Loops never count. An edge to a label outside V also makes no contribution to this degree.

**Try the definition**<br>
For vertex declarations [1, 1, 2] and edges (1, 2), (2, 1), (1, 1), (1, 9), both declared vertices have degree one. The graph satisfies [A5](#def-A5), but has too few vertices to supply the tour required by [A2](#def-A2).

---

<a id="def-A6"></a>

### A6 · A Hamiltonian tour

`SmithOdd.IsTour`  ·  [Problem.lean  ·  20–22](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L20-L22)

```lean
def IsTour (G : Graph) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ 3 ≤ p.length ∧
    (p : Cycle ℕ).Chain G.toSimpleGraph.Adj
```

**Mathematics**<br>
For p = [v₀, …, vₖ₋₁], require k ≥ 3, each label in V to occur exactly once, no other labels, and adjacency of each vᵢ to the entry at index (i + 1) modulo k. In particular the last vertex must be adjacent to the first.

**Reading the Lean**<br>
`Nodup` forbids repetition. The two directions of `↔` give both containment and coverage. Together they make the list a permutation of the distinct declared vertices. The conversion to `Cycle ℕ` makes `Chain` test the wraparound edge. Although `toSimpleGraph` lives on all natural numbers, the membership condition puts every tested endpoint in V.

> **Closing the cycle**<br>
> On the four-cycle with successive labels 1, 2, 3, 4, the list [1, 2, 3, 4] succeeds. Appending 1 explicitly violates `Nodup`. Removing the edge {4, 1} makes the original list fail `Chain` even though all three consecutive pairs remain adjacent.

<a id="top-6"></a>

## When is a tour different?

_A · Depth 1 · PDF page 6_

<a id="def-A7"></a>

### A7 · An acceptable answer

`SmithOdd.Another`  ·  [Problem.lean  ·  48–49](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L48-L49)

```lean
def Another (x : Instance) (p : List ℕ) : Prop :=
  IsTour x.val.1 p ∧ tourEdges p ≠ tourEdges x.val.2
```

**Mathematics**<br>
For x = (G, q), a list p solves the search problem exactly when p is a Hamiltonian tour of G and E(p) ≠ E(q). Equivalently, some unordered pair occurs as a cyclic adjacency in exactly one of p and q.

**Reading the Lean**<br>
The first conjunct checks the proposed tour against `x.val.1`, the graph. The second compares its edge set with that of `x.val.2`, the supplied tour. A change of starting position or direction can change the list without solving the problem. No condition asks p to traverse a particular edge or to be disjoint from q.

**Quantifiers in [A0](#def-A0)**<br>
The existence clause uses `Another` by name. The last clause writes out its two conditions as successive hypotheses. For propositions P, Q and R, the statement `P → Q → R` is equivalent to `(P ∧ Q) → R`. The two clauses use the same answer rule.

---

<a id="def-A8"></a>

### A8 · The cyclic edge set

`SmithOdd.tourEdges`  ·  [Problem.lean  ·  28–29](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L28-L29)

```lean
def tourEdges (p : List ℕ) : Finset (Sym2 ℕ) :=
  ((p.zip (p.drop 1 ++ p.take 1)).map (fun e => s(e.1, e.2))).toFinset
```

**Mathematics**<br>
For a nonempty list p of length k, E(p) is the set of unordered pairs of consecutive entries with indices taken modulo k. For the empty list E(p) is empty. A singleton contributes a diagonal pair, which can never arise from a valid tour.

**Reading the Lean**<br>
`drop 1` removes the first entry and `take 1` recovers it. Concatenating them rotates the list left by one place. `zip` pairs aligned entries, `s(e.1, e.2)` forms an unordered pair in `Sym2 ℕ`, and `toFinset` forgets multiplicities and order. The function itself accepts any list. [A6](#def-A6) enforces validity when the function is used in [A7](#def-A7).

```
p                 [1, 2, 3, 4]
p.drop 1 ++ …     [2, 3, 4, 1]
zip               [(1,2), (2,3), (3,4), (4,1)]
E(p)              {{1,2}, {2,3}, {3,4}, {1,4}}
```

<a id="top-7"></a>

## The raw input and a worked example

_A · Depth 2 · PDF page 7_

<a id="def-A9"></a>

### A9 · The underlying pair

`SmithOdd.encRaw`  ·  [Problem.lean  ·  38–39](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L38-L39)

```lean
abbrev encRaw : (Graph × List ℕ) ↪ List Bool :=
  encProd encGraph (encList encNat)
```

**Mathematics**<br>
Let δ(w) replace each bit b of w by the pair 1b and append a final 0. If g encodes G and t encodes the list q, the raw pair is encoded by the concatenation δ(g)t. The graph encoding records the vertex list and the list of edge pairs using binary natural numbers.

**Reading the Lean**<br>
`encProd` combines two encoders. Its framing tells the reader where the first field ends. `encList encNat` encodes each entry separately and joins the framed words. There is no validity hypothesis on `encRaw`. [A3](#def-A3) simply applies this injection to the underlying pair of an instance.

---

<a id="cycles"></a>

### One graph, three undirected cycles

Take the complete graph on [1, 2, 3, 4] and supply q = [1, 2, 3, 4]. Every degree is three. Choose {1, 2} to witness [A4](#def-A4). Heavy lines show the tour and thin lines the remaining edges. Only the four numbered points are vertices.

![The three undirected tours of the complete graph on four vertices. The first is supplied. Of the two alternatives, one keeps edge 12 and one omits it.](tours.svg)

| Proposed list | Answer? | Check against the supplied tour |
| --- | --- | --- |
| `[2,3,4,1]` | No | Rotation. Every edge is unchanged. |
| `[1,4,3,2]` | No | Reverse direction. Every edge is unchanged. |
| `[1,2,4,3]` | Yes | Uses {2, 4} and keeps {1, 2}. |
| `[1,3,2,4]` | Yes | Uses {1, 3} and omits {1, 2}. |

The two positive cases also show why a decoder that works only for tours through a chosen edge would leave a gap in [A0](#def-A0). This example tests the definitions. It need not occur as a particular output of the reduction.

<a id="top-8"></a>

## Hardness with block certificates

_B · Theorem statements · PDF page 8_

PPA consists of search problems that reduce in polynomial time to the undirected parity problem, have polynomial-time verifiers and have answers of polynomially bounded length. Circuit LEAF is complete for this class. In the next four theorems a solver returns bits. The input promise and the interpretation of those bits vary independently.

<a id="def-B0a"></a>

### B0a · All odd-degree instances

`SmithOdd.SMITH_odd_ppaHard`  ·  [PPAHardness.lean  ·  70](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/PPAHardness.lean#L70)

```lean
theorem SMITH_odd_ppaHard : PPAHardnessGoal
```

**Mathematics**<br>
Every search problem in PPA has a polynomial-time search reduction to odd-degree SMITH with a supplied Hamiltonian tour. The solver returns a word of exactly m² bits, where m is the length of the vertex declaration list. This word must decode to another tour.

**Reading the Lean**<br>
The entire proposition is named `PPAHardnessGoal`. Unfolding [B1](#def-B1) reveals the input encoding [A3](#def-A3) and the answer predicate [B6](#def-B6). A proof of this theorem supplies reductions for every problem in the class. The compact statement leaves the source problem LEAF implicit in the proof.

---

<a id="def-B0b"></a>

### B0b · The additional degree promise

`SmithOdd.TwoHubs.ppaHard`  ·  [TwoHubs.lean  ·  91](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L91)

```lean
theorem ppaHard : SearchHard @PPA enc Problem
```

**Mathematics**<br>
The same hardness holds when the target graph must have two adjacent vertices of equal degree and every other vertex must have degree three. The supplied tour and the block answer rule are unchanged.

**Reading the Lean**<br>
Here `SearchHard` is visible. The two unqualified names `enc` and `Problem` live in `SmithOdd.TwoHubs`. Their common domain is the restricted subtype [B2](#def-B2). A reduction into that subtype must establish the degree restriction whenever it builds an output. The solver is given only the graph and its initial tour.

> **Which result is stronger?**<br>
> A solver for all odd-degree instances would solve the restricted ones as well. The restriction therefore strengthens the hardness result. It allows the two degrees to grow, so the cubic case remains a separate question.

<a id="top-9"></a>

## Hardness with lists of labels

_B · Theorem statements · PDF page 9_

<a id="def-B0c"></a>

### B0c · All odd-degree instances

`SmithOdd.SMITH_odd_list_ppaHard`  ·  [PPAHardness.lean  ·  74](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/PPAHardness.lean#L74)

```lean
theorem SMITH_odd_list_ppaHard : SearchHard @PPA encSMITH ListAnswer
```

**Mathematics**<br>
Every problem in PPA reduces to odd-degree SMITH with answers given by a list of vertex labels encoded in binary. A word is accepted if and only if it is the list encoding of an alternative Hamiltonian tour.

**Reading the Lean**<br>
The encoder `encSMITH` describes what the solver receives. The predicate `ListAnswer` describes what it may return. Separating those roles makes the change from [B0a](#def-B0a) easy to see. The domain stays fixed, and only the way in which the returned bits describe a tour changes.

---

<a id="def-B0d"></a>

### B0d · The additional degree promise

`SmithOdd.TwoHubs.list_ppaHard`  ·  [TwoHubs.lean  ·  111](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L111)

```lean
theorem list_ppaHard : SearchHard @PPA enc (fun x => ListAnswer x.val)
```

**Mathematics**<br>
Every PPA search problem reduces to the restricted odd-degree problem with a supplied tour and a list answer. All alternative tours on the output graph remain acceptable.

**Reading the Lean**<br>
The function `fun x => ListAnswer x.val` takes a restricted instance x and forgets the extra shape proof. Its result is still a predicate on bit strings. Applying that predicate to w tests `ListAnswer x.val w`. Nothing in this operation filters the answer by the witnesses to the shape promise.

### Four ways to state the target

| Input type | Blocks of bits | List of labels |
| --- | --- | --- |
| Odd degrees and supplied tour | [B0a](#def-B0a)  ·  [B6](#def-B6) | [B0c](#def-B0c)  ·  [B5](#def-B5) |
| Same, plus the shape in [A4](#def-A4) | [B0b](#def-B0b)  ·  [B4](#def-B4) and [B6](#def-B6) | [B0d](#def-B0d)  ·  [B5](#def-B5) |

> **From the restricted reduction to [A0](#def-A0)**<br>
> In [A0](#def-A0) the decoder takes the actual list p. To apply the bit-string decoder, first encode p with [B7](#def-B7). The existential quantifier in [B5](#def-B5) can then use p itself as its witness. LEAF is total, which supplies the existence clause for every input in [A0](#def-A0).

<a id="top-10"></a>

## How Lean states hardness

_B · Depth 1 · PDF page 10_

<a id="def-B1"></a>

### B1 · The hardness proposition

`SmithOdd.PPAHardnessGoal`  ·  [LeafSource.lean  ·  17](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/LeafSource.lean#L17)

```lean
def PPAHardnessGoal : Prop := SearchHard @PPA encSMITH SMITH_odd
```

**Mathematics**<br>
For every input type X, encoding e and search relation R in PPA for e, there are polynomial-time maps f and g. For each x ∈ X, if R has a solution at x, the target has a solution at f(x). For every word w solving that target, g(x, w) solves R at x.

**Reading the Lean**<br>
`SearchHard` supplies the universal quantifiers and the definition of search reduction. The `@` in `@PPA` exposes the normally implicit type argument so that the library can range over source types. `encSMITH` fixes the encoding of the target and `SMITH_odd` its test for a solution. Naming this proposition introduces no assumption that it is true. [B0a](#def-B0a) proves it.

**What is timed**<br>
The library bounds time and space on a multitape Turing machine by polynomials in the encoded input length. For the second map the input includes both x and w. In [A0](#def-A0) the corresponding inputs are a and the pair (a, p). The LEAF width is in unary. Graph labels and list entries are in binary. `encBits` leaves the output bits unchanged.

---

<a id="def-B2"></a>

### B2 · The restricted input type

`SmithOdd.TwoHubs.Restricted`  ·  [TwoHubs.lean  ·  18](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L18)

```lean
abbrev Restricted := {x : Instance // Shape x.val.1}
```

**Mathematics**<br>
The restricted domain consists of the pairs (G, q) satisfying [A2](#def-A2) for which G also satisfies [A4](#def-A4). In particular oddness holds even at the two vertices whose degrees may differ from three.

**Reading the Lean**<br>
Read the nested subtypes from the inside out. A value x in the defining expression already has type `Instance`, so `x.val.1` is the graph. For a value `y : Restricted`, `y.val` is an instance, `y.val.val` is the underlying pair and `y.val.val.1` is G. The new proof states that a pair of vertices exists. It adds no vertex labels to the input.

> **A quick way to check the scope**<br>
> [A0](#def-A0) gives an output for every circuit triple. [B2](#def-B2) describes the allowed targets even when they do not arise from that construction. The existence clause of [A0](#def-A0) only covers the image of the builder.

<a id="top-11"></a>

## Forgetting a proof

_B · Depth 1 · PDF page 11_

<a id="def-B3"></a>

### B3 · The restricted encoding

`SmithOdd.TwoHubs.enc`  ·  [TwoHubs.lean  ·  20–22](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L20-L22)

```lean
def enc : Restricted ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)
```

**Mathematics**<br>
If y consists of an instance x and a proof of the shape restriction, its encoding is exactly the encoding of x. The restricted encoding is injective.

**Reading the Lean**<br>
`toFun` forgets one layer of proof and applies [A3](#def-A3). The anonymous function after `inj'` receives the two inputs and an equality h of their encodings. The underscores leave the inputs unnamed. The proof first recovers equality of instances and then uses `Subtype.ext` to conclude equality in the restricted type.

---

<a id="def-B4"></a>

### B4 · The restricted answer relation

`SmithOdd.TwoHubs.Problem`  ·  [TwoHubs.lean  ·  24](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L24)

```lean
def Problem (x : Restricted) (w : List Bool) : Prop := SMITH_odd x.val w
```

**Mathematics**<br>
For any restricted input y and word w, w solves the restricted problem if and only if it solves the ordinary block-certificate problem on the underlying instance x.

**Reading the Lean**<br>
The body simply applies [B6](#def-B6) to `x.val` and w. This equality holds by unfolding the definition. No adjacency or degree check occurs here, since those promises already belong to the type of the input. A solver can return a word describing any valid alternative.

### Two proof declarations produced by Lean

The traversal also finds the proofs stored in the two encoders. Below are their types with local names simplified. The arrows in the second line express injectivity explicitly.

```lean
encSMITH._proof_1   : Function.Injective (fun x : Instance => encRaw x.val)
TwoHubs.enc._proof_1 : ∀ x y : TwoHubs.Restricted,
  encSMITH x.val = encSMITH y.val → x = y
```

Both belong to `SmithOdd`. They are the obligations met by `inj'` in [A3](#def-A3) and [B3](#def-B3). Lean generated their names when it elaborated the definitions. They introduce no further data or conditions on solutions.

<a id="top-12"></a>

## Two meanings of a bit string

_B · Depths 1 and 2 · PDF page 12_

<a id="def-B5"></a>

### B5 · The list answer

`SmithOdd.ListAnswer`  ·  [HubVerifier.lean  ·  63](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/HubVerifier.lean#L63)

```lean
def ListAnswer (x : Instance) (w : List Bool) := ∃ p, Another x p ∧ w = Double.encTour p
```

**Mathematics**<br>
For an instance x, accept w precisely when there is an alternative tour p of x with w equal to the encoding of the list p under [B7](#def-B7).

**Reading the Lean**<br>
The condition `∃ p` asks for a list and the conjunction requires two facts about that very list. The equality requires the exact encoding. As [B7](#def-B7) is injective, a word can describe at most one list by this rule. Several lists can still represent the same undirected cycle, because a list retains its starting position and direction.

**A useful equivalence**<br>
For any list p, `ListAnswer x (Double.encTour p) ↔ Another x p`. The reverse implication takes p as witness. In the forward implication, injectivity forces the witness to be p. The companion file proves this as `lists_exact`.

---

<a id="def-B6"></a>

### B6 · The block answer

`SmithOdd.SMITH_odd`  ·  [Problem.lean  ·  52–54](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L52-L54)

```lean
def SMITH_odd (x : Instance) (w : List Bool) : Prop :=
  w.length = x.val.1.vertices.length ^ 2 ∧
    Another x (Graph.decodeVertexList x.val.1.vertices w)
```

**Mathematics**<br>
Let V be the original list of declared labels, m its length and r the number of distinct labels. Require |w| = m². Split w into m successive blocks of m bits. In each of the first r blocks, count the ones and use that count as a zero-based index into V. Out-of-range indices give label 0. The resulting list p must satisfy [A7](#def-A7).

**Reading the Lean**<br>
The left side of `∧` enforces the exact length. The right side passes the result of the imported `Graph.decodeVertexList` to the same `Another` predicate as [B5](#def-B5). The decoder uses the original list for lookup even when it contains repeated declarations. Only the first r blocks contribute labels, so unused blocks still count toward the required length.

> **A boundary case**<br>
> For V = [0, 1, 2, 3, 0], 25 ones decode to [0, 0, 0, 0]. Each lookup uses index five and falls back to label 0. The repeated labels fail [A6](#def-A6). With V = [1, 2, 3, 4, 1] on the complete graph, block counts 0, 1, 3, 2 give a valid alternative to [1, 2, 3, 4] regardless of the fifth block.

<a id="top-13"></a>

## Reading the bits by hand

_B · Depth 2 · PDF page 13_

<a id="def-B7"></a>

### B7 · The tour encoding

`SmithOdd.Double.encTour`  ·  [DoublePoly.lean  ·  19](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/DoublePoly.lean#L19)

```lean
abbrev encTour := encList encNat
```

**Mathematics**<br>
Encode each natural number in binary, least significant bit first, with 0 represented by the empty word. Frame each word by changing b to 1b for each bit and appending a single 0. Concatenate the framed words in list order.

**Reading the Lean**<br>
The abbreviation specializes the library list encoder to `encNat`. It is exactly the list encoder used for both the input tour in [A9](#def-A9) and the candidate in the second input of [A0](#def-A0). For [1, 2] the raw words are 1 and 01. The framed words are 110 and 10110, producing 11010110. This short list illustrates serialization only.

---

<a id="certificates"></a>

### Two certificates for the same answer

Return to the complete graph on [page 7](#cycles). The list V is [1, 2, 3, 4]. The candidate [1, 2, 4, 3] has lookup indices 0, 1, 3, 2. Here are two accepted [B6](#def-B6) words, with spaces added between blocks.

| Block | First word | Second word | Ones | V[index] |
| --- | --- | --- | --- | --- |
| 1 | `0000` | `0000` | 0 | 1 |
| 2 | `1000` | `0100` | 1 | 2 |
| 3 | `1110` | `1110` | 3 | 4 |
| 4 | `1100` | `1100` | 2 | 3 |

The second block changes, but its count stays one. Both 16-bit words decode to the same tour. In the [B5](#def-B5) convention this particular list has a single encoding, shown below with the entry boundaries restored.

```
Label              1       2       4       3
Binary             1       01      001     11
Framed             110     10110   1010110 11110
```

> **What the two formulations share**<br>
> A solution exists under [B5](#def-B5) exactly when one exists under [B6](#def-B6). The bit strings and their lengths may differ. The proof `witnesses` establishes both equivalences for every instance. At depth three the search reaches [A8](#def-A8) again and discovers nothing new.

<a id="top-14"></a>

## A second formulation in Lean

_Checks · Interpretation · PDF page 14_

The companion file `Checks.lean` states the reduction again, using direct tests on the lists of labels and edges. This gives a way to check the interpretation of the original vocabulary without reading the construction. Here is the type proved from [A0](#def-A0).

```lean
theorem explicit_statement :
    ∃ (make : Data → Graph × List ℕ) (readBack : Data × List ℕ → List Bool),
      ComputableInPolyTime make encLeaf (encProd encGraph (encList encNat)) ∧
      ComputableInPolyTime readBack (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, (∀ v ∈ (make a).1.vertices, Odd (degree (make a).1 v)) ∧
        cycleList (make a).1 (make a).2 ∧ pairShape (make a).1) ∧
      (∀ a, ∃ p, cycleList (make a).1 p ∧ different p (make a).2) ∧
      (∀ a p, cycleList (make a).1 p → different p (make a).2 →
        answer a (readBack (a,p)))
```

**Mathematics**<br>
The output is now an ordinary pair. For every input, the neighbor counts are odd, the supplied list closes to a spanning cycle, and the exceptional pair exists. Some other spanning cycle exists, and every such cycle yields a valid LEAF word.

**Reading the Lean**<br>
The promise previously hidden in `Instance` now appears beside `pairShape`. The definition `cycleList` appends the first entry before checking each successive edge. The predicate `different` asks for a pair that occurs consecutively, in either order after a rotation, in exactly one list. The predicate `answer` uses the mutual-neighbor rule on [page 3](#leaf-rule).

| Checked in Lean | What the result establishes |
| --- | --- |
| `degree_eq`, `odd_iff` | Counting distinct declared neighbors gives the induced degree and the same oddness test. |
| `shape_iff`, `tour_iff` | Direct tests on the lists give exactly [A4](#def-A4) and [A6](#def-A6). |
| `edge_iff`, `different_iff` | For lists of length at least two, membership in [A8](#def-A8) is precisely cyclic adjacency. [A6](#def-A6) implies this length bound. |
| `answer_iff`, `reversal` | [A7](#def-A7) agrees with the direct answer test. Reversal preserves [A8](#def-A8) for every list, including the empty one. |
| `unique_iff`, `leaf_iff` | The parity test matches existence of a unique distinct mutual neighbor. The special rule at zero agrees with LEAF. |

Further checks expand the quantifiers in [B1](#def-B1) (hardness_iff), the bits of the encodings in [A3](#def-A3), [A9](#def-A9), [B3](#def-B3) and [B7](#def-B7), and both answer rules (list_iff and block_iff). The derivation reuses [A0](#def-A0) and proved lemmas about lists and graphs, so it checks interpretation without independently reproving hardness.

<a id="top-15"></a>

## How to audit the coverage

_Checks · Coverage · PDF page 15_

### What the traversal visits

`Dependencies.lean` asks Lean which constants occur in each elaborated theorem type. For a definition it also inspects the defining expression. It queues project names in discovery order, processes each once per pass, and records imported names with their owning modules. It does not enter theorem proofs. In particular, local variables such as `build` and `decode` are not named definitions to expand.

The two passes find five theorem statements, 16 distinct definitions and abbreviations written for the project, and two generated proofs. There are 74 distinct external names at the boundary. Every direct reference appears in `dependencies.jsonl`. [A5](#def-A5) occurs already at depth one because a projection from the subtype carries the promise predicate as an implicit argument.

<a id="imports"></a>

### Where to look in the imported libraries

| Concept | Library file and lines |
| --- | --- |
| Graph, induced adjacency, blocks | Frontier  ·  Problems/Graph.lean  99–135, 398–400 |
| Hardness and reductions | Frontier  ·  Classes/TFNP.lean  415–428 |
| PPA, LEAF codes and relation | Frontier  ·  TFNP/Subclasses.lean  314, 506, 548, 571 |
| Neighbors and the zero rule | Frontier  ·  Subclasses/Principles.lean  276–302 |
| Polynomial time | Frontier  ·  MultiTape/PolyTime.lean  62–65 |
| Pair, list and binary encodings | Cslib  ·  Encoding/Basic.lean  76, 93, 161, 194 |
| Framing | Cslib  ·  Encoding/Delimit.lean  45 |
| Cyclic chains, unordered pairs | Mathlib  ·  List/Cycle.lean  792, 824 and Sym/Sym2.lean  198 |

### How much assurance do the checks give?

The companion file proves general equivalences and checks concrete cases, including a graph with a Hamiltonian tour and the shape promise but two even degrees. The three reported axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The accompanying Python comparison tests selected functions on finite inputs. [A0](#def-A0) leaves the choice of gate networks open, so it specifies no unique graph-producing executable.

> **Source version**<br>
> Smith_PPA_hard at `02936726604a4c24525a723d0c7a179fa1299449`, Lean 4.37.0-rc2. The package revisions are in `lean/lake-manifest.json`. The accompanying README gives the commands for reproducing the checks and the traversal.

<a id="top-16"></a>

## Appendix  ·  CSLib Frontier

_Appendix · CSLib Frontier · PDF page 16_

The 13 entries below are imported from CSLib Frontier. They appear in the order Lean first encountered them in passes [A](#def-A0) and [B](#def-B0a). Each entry stops at the library declaration itself. The four basic encoders from the separate CSLib package remain at the boundary on [page 15](#imports).

| Entry | Topic | PDF page |
| --- | --- | --- |
| [C1](#def-C1) | [Polynomial time](#def-C1) | [16](#def-C1) |
| [C2](#def-C2) | [Encoding the LEAF input](#def-C2) | [17](#def-C2) |
| [C3](#def-C3) | [Graph data](#def-C3) | [17](#def-C3) |
| [C4](#def-C4) | [The LEAF answer rule](#def-C4) | [18](#def-C4) |
| [C5](#def-C5) | [Two lists for a circuit](#def-C5) | [18](#def-C5) |
| [C6](#def-C6) | [The vertex list](#def-C6) | [19](#def-C6) |
| [C7](#def-C7) | [The graph on declared labels](#def-C7) | [19](#def-C7) |
| [C8](#def-C8) | [Deciding adjacency](#def-C8) | [20](#def-C8) |
| [C9](#def-C9) | [Undirected adjacency](#def-C9) | [20](#def-C9) |
| [C10](#def-C10) | [Encoding a graph](#def-C10) | [21](#def-C10) |
| [C11](#def-C11) | [Hardness under search reductions](#def-C11) | [21](#def-C11) |
| [C12](#def-C12) | [The class PPA](#def-C12) | [22](#def-C12) |
| [C13](#def-C13) | [Reading a block certificate](#def-C13) | [22](#def-C13) |

<a id="def-C1"></a>

### C1 · Polynomial time · CSLib Frontier

`Turing.MultiTapeTM.ComputableInPolyTime`  ·  [PolyTime.lean  ·  62–66](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Machines/Turing/MultiTape/PolyTime.lean#L62-L66)

```lean
structure ComputableInPolyTime {α β : Type*} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) : Prop where
  /-- Polynomially bounded time and space bounds and a machine computing `f` within them. -/
  exists_bounds : ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s
```

**Mathematics**<br>
For fixed input and output encodings, a single multitape Turing machine computes f on encoded inputs. Its running time and space are bounded by polynomially bounded functions of the input bit length.

**Reading the Lean**<br>
`structure … : Prop` packages a proposition with one field. A proof of `exists_bounds` supplies time and space bounds t and s and proves that a machine meets both. In [A0](#def-A0) the first use measures the LEAF input. The second measures the encoding of the pair consisting of that input and the candidate list.

**Used in**  [A0](#def-A0)

> **Source of the Lean excerpts**<br>
> CSLib Frontier, revision `7c25159ebb6c524deab1ccb0128ec99b9b4c1baf`. Copyright © 2026 Samuel Schlesinger. The TFNP file also credits Christian Reitwiessner. The PDF includes the Apache 2.0 license and notices as attachments. Click a filename for the original source or a “Used in” label to return to the project.

<a id="top-17"></a>

## What the reduction reads and writes

_Appendix · CSLib Frontier · PDF page 17_

<a id="def-C2"></a>

### C2 · Encoding the LEAF input · CSLib Frontier

`Cslib.Complexity.encLeaf`  ·  [Subclasses.lean  ·  548–549](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L548-L549)

```lean
abbrev encLeaf : (ℕ × CircuitCode × CircuitCode) ↪ List Bool :=
  encProd encUnary (encProd encCode encCode)
```

**Mathematics**<br>
An input (n, C₁, C₂) is encoded as a pair whose first component is n in unary and whose second component is the pair of circuit codes. The resulting bit string determines the entire triple.

**Reading the Lean**<br>
Read `encProd` from the outside in. The outer product separates the width from the circuit data. The inner product keeps the two circuits in order. The unary representation of n uses n ones before framing. Thus writing a word of width n takes at most linear time in the length of the input encoding.

**Used in**  [A0](#def-A0)

**Why unary matters**<br>
The implicit graph can have 2ⁿ vertices. The encoding pays for the width of a vertex name and the two circuits. It does not list all the vertices.

---

<a id="def-C3"></a>

### C3 · Graph data · CSLib Frontier

`Cslib.Complexity.Graph`  ·  [Graph.lean  ·  99–104](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L99-L104)

```lean
structure Graph where
  /-- The declared vertices of the graph, possibly with repetitions. -/
  vertices : List ℕ
  /-- The declared edges of the graph as pairs of vertex identifiers. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited
```

**Mathematics**<br>
A graph presentation G is an ordered pair (V, L) of finite lists. V consists of natural-number labels. L consists of ordered pairs of natural numbers. Neither list is required to have distinct entries.

**Reading the Lean**<br>
The two fields under `structure Graph where` describe the stored lists. No field certifies that the endpoints occur in V or that edges are given in both orders. The `deriving` line supplies standard operations on the stored data, including equality. [C7](#def-C7) and [C9](#def-C9) explain how to read these data as a simple graph.

**Used in**  [A0](#def-A0), [A2](#def-A2), [A3](#def-A3), [A4](#def-A4), [A5](#def-A5), [A6](#def-A6), [A7](#def-A7), [A9](#def-A9), [B0d](#def-B0d), [B2](#def-B2), [B3](#def-B3), [B4](#def-B4), [B6](#def-B6)

> **Keep the two graphs separate**<br>
> LEAF describes a graph implicitly by circuits. [A0](#def-A0) constructs a second graph, represented explicitly by the two lists in [C3](#def-C3). The degree restrictions in [A4](#def-A4) and [A5](#def-A5) apply to the latter.

<a id="top-18"></a>

## The circuit version of LEAF

_Appendix · CSLib Frontier · PDF page 18_

<a id="def-C4"></a>

### C4 · The LEAF answer rule · CSLib Frontier

`Cslib.Complexity.Leaf`  ·  [Subclasses.lean  ·  571–573](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L571-L573)

```lean
def Leaf : (ℕ × CircuitCode × CircuitCode) → List Bool → Prop :=
  leafRel Prod.fst (fun p => let ⟨⟨n, cN₁, _⟩, u⟩ := p; evalCircuitCode n cN₁ u)
    (fun p => let ⟨⟨n, _, cN₂⟩, u⟩ := p; evalCircuitCode n cN₂ u)
```

**Mathematics**<br>
For a triple (n, C₁, C₂), the relation accepts an n-bit word u if u is zero and has even degree, or u is nonzero and has degree one. Distinct u and v are adjacent when each is among the other’s two circuit proposals.

**Reading the Lean**<br>
The result type ends in `List Bool → Prop`. After receiving the triple, `Leaf` still expects a candidate answer. `Prod.fst` selects the width. The two anonymous functions extract one circuit apiece and evaluate it on u. The imported `leafRel` supplies the parity rule. The definition here specializes that rule to circuits.

**Used in**  [A0](#def-A0)

**Check against [A1](#def-A1)**<br>
If both circuits propose the same confirmed neighbor, there is one edge. If a proposal is never reciprocated, it contributes no edge. The two cases are separated formally by `unique_iff` and `leaf_iff` in the companion file.

---

<a id="def-C5"></a>

### C5 · Two lists for a circuit · CSLib Frontier

`Cslib.Complexity.CircuitCode`  ·  [EvaluationTime.lean  ·  142](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Circuit/Boolean/EvaluationTime.lean#L142)

```lean
abbrev CircuitCode : Type := List (Op × List ℕ) × List ℕ
```

**Mathematics**<br>
A circuit code consists of a list of gates and a list of output wire numbers. A gate is an operation paired with a list of natural numbers identifying its input wires.

**Reading the Lean**<br>
The parentheses after the first `List` matter. Each list entry is a pair `Op × List ℕ`. The final `× List ℕ` belongs to the whole code and records which wires to output. The type can also represent missing arguments or invalid references. It does not contain an extra proof of well-formedness.

**Used in**  [A1](#def-A1)

> **An empty code**<br>
> For `([], [])` there are no gates and no requested output wires. The evaluator used in [C4](#def-C4) pads the empty output with false bits to obtain width n. When n is zero the output is empty.

<a id="top-19"></a>

## Labels and vertices

_Appendix · CSLib Frontier · PDF page 19_

<a id="def-C6"></a>

### C6 · The vertex list · CSLib Frontier

`Cslib.Complexity.Graph.vertices`  ·  [Graph.lean  ·  101](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L101)

```lean
  vertices : List ℕ
```

**Mathematics**<br>
The projection G ↦ V returns the original declaration list, preserving its order and repetitions. Its type is `Graph → List ℕ`.

**Reading the Lean**<br>
This line is a field of the structure in [C3](#def-C3). From it Lean generates the projection `Graph.vertices`. The expressions `G.vertices` and `Graph.vertices G` mean the same thing. Lean prints the generated definition below. The field and the projection describe one operation.

**Used in**  [A4](#def-A4), [A5](#def-A5), [A6](#def-A6), [B6](#def-B6)

```lean
@[reducible] def Cslib.Complexity.Graph.vertices : Cslib.Complexity.Graph → List ℕ :=
fun self => self.1
```

---

<a id="def-C7"></a>

### C7 · The graph on declared labels · CSLib Frontier

`Cslib.Complexity.Graph.induced`  ·  [Graph.lean  ·  129–130](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L129-L130)

```lean
def Graph.induced (G : Graph) : SimpleGraph {v // v ∈ G.vertices} :=
  G.toSimpleGraph.induce {v | v ∈ G.vertices}
```

**Mathematics**<br>
Let S be the set of natural numbers that occur in V. The induced graph has vertex set S and precisely the edges of [C9](#def-C9) whose two endpoints belong to S.

**Reading the Lean**<br>
Read `{v // v ∈ G.vertices}` as a type of labels with a membership proof. In the body, `{v | v ∈ G.vertices}` denotes the set used for restriction. These describe the same labels. Two occurrences of one label do not create two vertices. [A4](#def-A4) and [A5](#def-A5) take their degrees in this finite graph.

**Used in**  [A4](#def-A4), [A5](#def-A5)

> **One list, two counts**<br>
> If V = [1, 2, 3, 4, 1], then [C6](#def-C6) returns a list of length five while [C7](#def-C7) has four vertices. This explains why the block certificate in [B6](#def-B6) has 25 bits even though the decoded tour has four entries.

<a id="top-20"></a>

## How Lean tests an edge

_Appendix · CSLib Frontier · PDF page 20_

<a id="def-C8"></a>

### C8 · Deciding adjacency · CSLib Frontier

`Cslib.Complexity.Graph.instDecidableRelInducedAdj`  ·  [Graph.lean  ·  221–222](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L221-L222)

```lean
instance instDecidableRelInducedAdj (G : Graph) : DecidableRel G.induced.Adj := fun u v =>
  decidable_of_iff (G.adjBool u v = true) (by rw [adjBool_eq_true_iff, induced_adj])
```

**Mathematics**<br>
For each pair of declared vertices u and v, adjacency is decidable. The procedure supplies either a proof that u and v are adjacent or a proof that they are not.

**Reading the Lean**<br>
An `instance` lets Lean fill an argument automatically. Here `decidable_of_iff` transfers the result of the Boolean test `G.adjBool u v = true` to the proposition `G.induced.Adj u v`. The two rewrites justify that transfer. Lean uses this instance when counting neighbors for `degree` in [A4](#def-A4) and [A5](#def-A5). Its name is absent from their printed code.

**Used in**  [A4](#def-A4), [A5](#def-A5)

**Why it appears in this [appendix](#top-16)**<br>
Lean’s elaborated expression contains the choice of decision procedure. A reader following only the names typed by the authors would miss this library dependency.

---

<a id="def-C9"></a>

### C9 · Undirected adjacency · CSLib Frontier

`Cslib.Complexity.Graph.toSimpleGraph`  ·  [Graph.lean  ·  118–119](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L118-L119)

```lean
def Graph.toSimpleGraph (G : Graph) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ G.edges
```

**Mathematics**<br>
The vertex type here is all of ℕ. Two distinct labels u and v are adjacent if (u, v) or (v, u) occurs in the stored edge list. Repeated pairs give a single edge and loops give none.

**Reading the Lean**<br>
`SimpleGraph.fromRel` turns the relation “the ordered pair is in the list” into a symmetric, loop-free relation. This step does not yet consult the vertex list. [A6](#def-A6) can use it because the membership test on the tour already confines every endpoint to the declared labels.

**Used in**  [A6](#def-A6)

> **Why the restriction in [C7](#def-C7) matters**<br>
> With V = [1, 2] and L = [(1, 2), (1, 9)], the label 1 is adjacent to both 2 and 9 in [C9](#def-C9). Only 2 remains its neighbor in [C7](#def-C7). The degree used by [A5](#def-A5) is therefore one.

<a id="top-21"></a>

## The target of the reduction

_Appendix · CSLib Frontier · PDF page 21_

<a id="def-C10"></a>

### C10 · Encoding a graph · CSLib Frontier

`Cslib.Complexity.encGraph`  ·  [Graph.lean  ·  107–109](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L107-L109)

```lean
enc_structure encGraph : Graph where
  vertices : (encList encNat),
  edges : (encList (encProd encNat encNat))
```

**Mathematics**<br>
Encode the graph as a pair of framed lists. The first list encodes natural-number labels. Each entry of the second list encodes an ordered pair of natural numbers. The resulting map from graph presentations to bit strings is injective.

**Reading the Lean**<br>
`enc_structure` generates an encoder from the fields of a structure. Its arguments follow the two fields of [C3](#def-C3). Every name here refers to stored data. Reversing a pair or changing the order of the edge list can change the code even if adjacency is unchanged. [A9](#def-A9) combines this code with the supplied tour.

**Used in**  [A9](#def-A9)

**A useful distinction**<br>
The framing keeps the two lists separate. It remains possible to recover the original inputs even though [C7](#def-C7) and [C9](#def-C9) discard information when interpreting them as a simple graph.

---

<a id="def-C11"></a>

### C11 · Hardness under search reductions · CSLib Frontier

`Cslib.Complexity.SearchHard`  ·  [TFNP.lean  ·  424–426](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP.lean#L424-L426)

```lean
def SearchHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (S : β → List Bool → Prop) : Prop :=
  HardUnder (fun enc => SearchReducible enc encB) @𝒞 S
```

**Mathematics**<br>
Fix an encoding of target inputs and an answer relation S. For every input type, every encoding of that type and every search relation R in the class, there must be a polynomial-time search reduction from R to S.

**Reading the Lean**<br>
The first argument is a class indexed by the source encoding. `HardUnder` ranges over source problems, while the function `fun enc => SearchReducible enc encB` fixes the target encoding. In [B1](#def-B1) the class is PPA and the target relation is `SMITH_odd`. An occurrence of `SearchHard` alone says nothing about the target’s membership in that class.

**Used in**  [B0b](#def-B0b), [B0c](#def-B0c), [B0d](#def-B0d), [B1](#def-B1)

> **What to check in a reduction**<br>
> A solution must exist at the target whenever one exists at the source. Every valid target solution must also give a valid source solution. In [A0](#def-A0) these obligations are visible separately.

<a id="top-22"></a>

## The class and the answer format

_Appendix · CSLib Frontier · PDF page 22_

<a id="def-C12"></a>

### C12 · The class PPA · CSLib Frontier

`Cslib.Complexity.PPA`  ·  [Subclasses.lean  ·  314–320](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L314-L320)

```lean
def PPA (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime N₁ (encProd enc encBits) encBits ∧
    ComputableInPolyTime N₂ (encProd enc encBits) encBits ∧
    PreservesWidth n N₁ ∧ PreservesWidth n N₂ ∧
    SearchReducible enc enc R (leafRel n N₁ N₂)}
```

**Mathematics**<br>
For a fixed input encoding, PPA consists of polynomially balanced search relations with polynomial-time verifiers that reduce to an undirected leaf problem. The vertex width n, written in unary, and both width-preserving proposal functions must be computable in polynomial time.

**Reading the Lean**<br>
`{R | …}` describes a set of relations. `R ∈ FNP enc` gives the balance and verification conditions. The witnesses n, N₁ and N₂ describe a family of implicit graphs. The two `PreservesWidth` clauses apply to inputs of the prescribed width. The final line requires the search reduction. [C4](#def-C4) gives the specific circuit problem used to prove hardness.

**Used in**  [B0b](#def-B0b), [B0c](#def-B0c), [B0d](#def-B0d), [B1](#def-B1)

---

<a id="def-C13"></a>

### C13 · Reading a block certificate · CSLib Frontier

`Cslib.Complexity.Graph.decodeVertexList`  ·  [Graph.lean  ·  398–400](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L398-L400)

```lean
def decodeVertexList (V : List ℕ) (w : List Bool) : List ℕ :=
  (List.range V.dedup.length).map fun a =>
    V.getD ((List.range V.length).countP fun c => w.getD (V.length * a + c) false) 0
```

**Mathematics**<br>
Write m for the length of V and r for its number of distinct labels. For each a from 0 to r − 1, count the ones among bits am through am + m − 1 of w. Use the count as a zero-based index into V. A missing bit counts as zero and a missing label defaults to 0.

**Reading the Lean**<br>
The outer `List.range` determines how many labels to return. The inner one determines how many bits to read per label. `countP` counts true bits. The two `getD` calls supply defaults. This is a total function on words of any length. [B6](#def-B6) separately enforces the length m² and the alternative-tour condition.

**Used in**  [B6](#def-B6)

> **An extra bit**<br>
> Appending one bit to a valid 16-bit word on [page 13](#certificates) leaves the four decoded labels unchanged. [B6](#def-B6) still rejects the 17-bit word. The file `Checks.lean` tests both facts.

[Reproduction instructions](README.md) · [Dependency inventory](Inventory.md) · [Statement checks](Checks.lean) · [Lean and Python tests](../smith-test-audit/README.md)
