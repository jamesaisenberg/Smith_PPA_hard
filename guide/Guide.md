# Odd-degree SMITH is PPA-complete

Given a Hamiltonian cycle in a finite simple graph whose vertices all have odd degree, find a second Hamiltonian cycle. The cycle must change at least one edge. Lean proves PPA-completeness even if every vertex is cubic except for two adjacent vertices of equal odd degree greater than three.

```lean
theorem list_corollary :
    SearchComplete @PPA encSMITH ListAnswer ∧
      SearchComplete @PPA StrictHubs.enc StrictHubs.plain
```

This is [D001](#D001), the theorem with ordinary vertex lists as answers. The first conjunct concerns all odd-degree inputs. The second adds the strict two-hub promise. Neither the names of the hubs nor an upper bound on their degrees are supplied. The cubic case remains open.

* [01     What the statement quantifies over](#scope)
* [02     Hardness from LEAF to a second tour](#hard)
* [03     Why a leaf changes a calculation](#darts)
* [04     How a tour tests a change](#hole)
* [05     Why the path test survives in the actual graph](#local)
* [06     One edge, four cycles and the graph size](#example)
* [07     Membership by rotating a path](#member)
* [08     A four-vertex instance, down to its bits](#rotate)
* [09     Using the declaration catalog](#catalog)

Teal identifiers lead to the source entries. Start with the 33 results at depth zero, follow the definitions in breadth-first order or use the alphabetical index. The appendix stops at the first layer of CSLib Frontier.

* [Depth 0   D001–D033](#D001)
* [Depth 1   D034–D141](#D034)
* [Depth 2   D142–D266](#D142)
* [Depth 3   D267–D421](#D267)
* [Depth 4   D422–D573](#D422)
* [Depth 5   D574–D681](#D574)
* [Depth 6   D682–D725](#D682)
* [Depth 7   D726–D739](#D726)
* [Depth 8   D740–D747](#D740)
* [Appendix    /    CSLib Frontier    F01–F34](#F01)
* [Alphabetical index    /    All 781 entries](#index)

<a id="scope"></a>
## 1    Reading the main statement

### The input carries the promise

```lean
abbrev Instance := {x : Graph × List ℕ // AllOdd x.1 ∧ IsTour x.1 x.2}
```

The braces describe a subtype. The underlying data are a graph and a list. In Lean, x.val.1 is the graph and x.val.2 is the supplied tour. A proof certifies that every vertex has odd degree and that the list is a tour. Only the data contribute bits to the input encoding [D035](#D035).

### What makes an answer different?

```lean
def Another (x : Instance) (p : List ℕ) : Prop :=
  IsTour x.val.1 p ∧ tourEdges p ≠ tourEdges x.val.2
```

The list p must enumerate the declared vertices once, contain at least three entries and close up along edges ([D052](#D052)). Comparing edge sets ([D055](#D055)) identifies lists up to starting point and direction. On the same four vertices, [1, 2, 3, 0] and [0, 3, 2, 1] both describe the cycle [0, 1, 2, 3].

### Why are there two answer relations?

```lean
def ListAnswer (x : Instance) (w : List Bool) := ∃ p, Another x p ∧ w = Double.encTour p
```

[D036](#D036) requires the exact encoding of a replacement list. [D040](#D040) uses a square array of bits decoded to such a list. [F07](#F07) decodes a row by counting its ones. [D418](#D418) encodes a label using its first index in the vertex list. Both conversions take polynomial time. [D025](#D025) and [D026](#D026) check the list convention and bound answer length. [D002](#D002) and [D003](#D003) give the ordinary and strict results for the array convention.

### What does completeness require?

```lean
def SearchComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (S : β → List Bool → Prop) : Prop :=
  S ∈ 𝒞 encB ∧ SearchHard 𝒞 encB S
```

In the last line the calligraphic letter denotes the class. In [D001](#D001) the class is PPA ([F16](#F16)). Membership includes efficient verification and a polynomial bound on answers. Hardness means every problem in the class reduces to this one ([F18](#F18)). The explicit reduction format is [F19](#F19). The two directions use the same promised input and answer relation. [D023](#D023) gives membership and [D024](#D024) gives hardness. Those are precisely the two components of [D002](#D002).


<a id="hard"></a>
## 2    Hardness from LEAF to SMITH

### The direction of a search reduction

```lean
theorem leaf_reduces : SearchReducible encLeaf encSMITH Leaf SMITH_odd
```

The first map takes a LEAF input a to a graph with a known cycle. The second takes a and any other tour and returns a solution for a. [D005](#D005) gives both maps and their costs together. [D006](#D006) states the reduction again using elementary list and machine definitions.

### A promise that must be earned

```lean
def normalize (a : Input) : Known :=
  if h : known a = true then ⟨a,h⟩ else edgeInstance
```

Two distinct binary words are neighbors when each proposes the other. Duplicate proposals count once. If zero has even degree, it is already a solution ([F24](#F24)), even at width zero. The builder substitutes a fixed single edge in that branch, and the decoder returns the original zero. Otherwise, zero is a known leaf.

### From the known leaf to the supplied tour

```lean
def build (a : Input) : Instance := Double.build ((family M).input (Undirected.normalize a))
```

[D013](#D013) and [D014](#D014) isolate the path computation. In the full graph, [D015](#D015) classifies every valid state and [D016](#D016) gives one marked cycle per leaf. The builder deletes the marked edge in each of two copies and connects corresponding endpoints. Its supplied tour uses the known leaf on both sides.

### Why every returned tour works

```lean
theorem decode_ok (a : Input) (p : List ℕ) (ht : IsTour (build M a).val.1 p)
    (hne : tourEdges p ≠ tourEdges (build M a).val.2) : Leaf a (decode M (a,p))
```

Any cycle spanning both sides must use both crossing edges. Restoring the marks produces an ordered pair of cycles, hence two leaves by [D017](#D017). A different edge set changes at least one side. [D431](#D431) selects a changed side and [D149](#D149) reads the corresponding vertex. [D005](#D005) bounds the graph by 1,040p vertices and 1,820p edges for p tape cells. It also bounds the decoder’s running time even on malformed lists. Its correctness needs the two hypotheses printed above.


<a id="darts"></a>
## 3    Why a leaf changes a calculation

### A missing choice singles out the leaves

```lean
def opt2 (a : Input) (l : Point) :=
  if leaf a l then (1 : Fin 3) else tag a (second a l).1 (second a l).2
```

Each edge u–v gives a five-position path from u through the dart (u, v), the unordered edge, then the dart (v, u) to v. Call the original nonisolated vertices and the edge objects left objects. The darts at each left object have distinct colors among 0, 1 and 2 ([D641](#D641) and [D708](#D708)). A leaf has only one dart, of color 0 or 2. [D487](#D487) gives it a fictitious second option of color 1.

### The one public deletion

```lean
def after (a : Input) (l : Point) (x y : Bool) :=
  before a l x y && !(leaf a l && x)
```

Encode the three colors by 00, 10 and 01. The first test [D317](#D317) accepts the two options. The new condition removes exactly code 10 at a leaf. Thus the assignments lost in [D083](#D083) have a direct interpretation. There is one for each leaf. [D086](#D086) fixes the rest of the public tape, including all unused bits.

### Why introduce the darts?

After deletion every surviving option is an incidence. Equivalently, specify a dart and choose its tail or its edge. The two descriptions permit the calculation to switch from pairs grouped by left object to pairs grouped by dart. A fixed incidence determines the gates of both lookups, so there is no extra choice of workspace.

### Why store intermediate values?

```lean
def run :=
  cx M z :: cy M z :: cv M z ::
    (writes (away M z) (F M z) ++ undo (cc M z :: writes (back M z) (G M z)))
```

The schedule first sets up the two options, then deletes the fictitious ones at V. It writes the other record one equation at a time ([D454](#D454)), then unwinds the reverse computation, ending with the choice of a left color. All changes except the public one have a target bit. At such a change no other engaged block reads that target. This isolation is the reason for the schedule.


<a id="hole"></a>
## 4    How a tour tests a change

### A marked tour makes a single choice

```lean
def State.Valid (L : Layout) (r : State) : Prop :=
  r.port ∈ L.ports ∧ L.MatchingExcept r.missing (L.attach r.port) ∧
    L.CoreJoined r.port r.missing
```

The hub h has a marked edge to the start s. A tour through that edge uses just one more hub edge, to some port. Each wire is a path from one core vertex to another through two ports. The port selected by h loses its ordinary attachment at a. All other wire paths are forced. Suppressing these paths redirects the selected end to s and leaves a hole at a.

### Degree two is only half of the test

Every core vertex other than a must omit exactly one core edge. The omitted edges form the matching [D190](#D190). The surviving graph is a union of cycles. [D192](#D192) requires all Boolean colorings constant along its connections to be constant on the core. This rules out a second component. Two codes containing the same omitted edges in different orders represent the same state [D091](#D091).

### The three ways to match four ends

Temporarily remove two pairs. A closed component elsewhere makes all three completions fail. Otherwise two paths remain. One pairing closes them separately, while two pairings join them into one circuit. Consequently the third pairing passes precisely when the first two disagree. The before and after states of a command use the first two pairings.

### Where the third pairing appears

```lean
def omitEdge (j i : ℕ) : Bool :=
  if i < j then decide (i%2 = 0) else decide (i%2 = 1)
```

On a path the missing matching alternates. At the hole both neighboring edges survive, shifting the alternation. Together with the redirected wire this realizes the third pairing. In [D077](#D077) the path is tested against the data supplied by the tape. Markers occupy private changes, leaving the public change accessible. We still have to justify that the storage rings give exactly those data and introduce no other successful holes.


<a id="local"></a>
## 5    From the path test to the graph

### A read is a choice of pairing

```lean
def data (a t x y : Bool) : Wiring :=
  [(0,25)] ++ signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 19 y
```

The four inputs a, t, x, y arrive in order t, x, a, y. Each contributes six terminals. The pair (0, 25) uses the remaining two. The old condition is a AND (NOT y). The new one toggles that value when t AND (NOT x) holds. See [D646](#D646) and [D647](#D647).

### How Y borrows a read from X

```lean
def pFront :=
  [turn (X M z) (x M z) false,load (Y M z) false,drop (X M z) true,
   turn (Y M z) (y M z) false,load (V M z) false,turn (V M z) 0 false]
```

Each cell stores a bit in an alternating phase around a ring. The physical table begins with Y, while the visits begin at X. X has already returned to idle when Y turns. Its first read carries the value Y needs. Three pairs in [D724](#D724) connect the shared terminals. [D361](#D361) spells out what these bridges must preserve.

### A hole in the parent ring

```lean
theorem full_test {a : ℕ} {v : Move} {b : ℕ → Bool}
    (hv : (frame M z).Hole a v) (hd : v.Valid (board M z))
    (hr : v.ring = 0) (hb : b 0 = true) :
    (frame M z).Test (blockGraph M z) a (state ((frame M z).write a v b)).missing ↔
      a = publicEnd M z ∧ v = publicMove ∧ Accepted M z ((markers M z).map (fun i => !b i))
```

With the parent phase normalized, connectivity is equivalent to the public opening and an accepted tape. [D014](#D014) forced path site 124 in the abstract test. [D123](#D123) and [D124](#D124) identify the corresponding opening on the board. [D362](#D362) transfers the test to the actual wires.

### A hole in a child ring

A nonconstant two-coloring that agrees along every surviving edge witnesses disconnection. [D718](#D718) gives this local obstruction for the base ring. [D672](#D672) extends the chain, [D019](#D019) supplies the exterior and [D354](#D354) lifts a witness to the full graph. Such a hole cannot produce a tour. These cases together yield the exact graph classification [D015](#D015).


<a id="example"></a>
## 6    One edge gives four cycles

### Start with two one-bit names

Use circuits that propose the constants one and zero. Each vertex names the other and itself. Removing self-proposals leaves one edge. Both endpoints are leaves and zero is the supplied leaf. The incidence path consists of vertex 0, dart (0, 1), the edge, dart (1, 0) and vertex 1.

### Locate the public change

```lean
def publicMove : Move := ⟨0,123⟩
```

Each of the two vertices offers a choice labeled 10, which the public test removes. The public turn is command 61 counting from zero. Its site in [D014](#D014) is twice 61 plus two, or 124. The corresponding slot in ring zero is 123. [D516](#D516) adds one to a positive slot.

### Count the graph in the companion example

```lean
theorem size_formula :
    r M z = 2 * L M z + 3 + 34 * Tape.size M z + 8 * ((reads M z).length - Tape.size M z) ∧
    f M z + 4 * Tape.size M z = r M z + 1
```

The Python example uses p = 127 tape cells, width d = 2 and 508 nonzero reads. By [D033](#D033) the command count L is 39 times 127 plus 95 times 2 plus 47, or 5,190. The formula above gives r = 17,749 and f = 17,242. [D027](#D027) and [D028](#D028) give 69,984 vertices, 122,216 edges and common hub degree 17,243. [D029](#D029) proves that this degree is unbounded across inputs.

### Which four cycles?

By [D017](#D017) the ordered pairs are (0, 0), (0, 1), (1, 0) and (1, 1). The first is supplied. For (0, 1) the first side agrees, so the decoder reads the second side and returns 1. In (1, 1) either side works. The equivalence excludes a fifth cycle. The counts use the companion implementation’s tape size. Lean and Python need not assign identical numeric labels.


<a id="member"></a>
## 7    Membership by rotating a path

### Fix the first oriented edge

```lean
theorem to_circuit_leaf : SearchReducible encSMITH encLeaf SMITH_odd Leaf
```

We now start with any promised SMITH instance. A port [D133](#D133) is a spanning path p starting with the same two vertices as the supplied tour Q, together with a legal pivot i. The pivot must be adjacent to the last vertex and must be neither the first vertex nor the last two positions ([D071](#D071)).

### One neighbor changes the path

```lean
def turn (p : List ℕ) (i : ℕ) := p.take (i+1) ++ (p.drop (i+1)).reverse
```

Reverse the part strictly after i. This preserves the first edge and gives a new path. Its pivot still works because the old successor becomes the endpoint. The same reversal restores p. Thus this move pairs up all legal ports without a fixed point.

### The other neighbor changes the pivot

```lean
def mate (l : List ℕ) (i : ℕ) := l.getD (l.length-1-l.idxOf i) 0
```

Reflect the pivot in the ordered list of legal pivots. When the number of choices is odd, only the middle one stays fixed. This self-proposal gives no edge. The rotation still supplies an edge, so just this port has degree one ([D030](#D030)).

### Why the remaining ports represent tours

```lean
theorem parity (hp : Path x p) : (pivots x p).length % 2 = 1 ↔ closes x p
```

The endpoint has odd degree. Its predecessor is excluded. Its edge to the first vertex, when present, is excluded too. All other neighbors are pivots. Thus there are oddly many pivots exactly for paths that close into tours. [D031](#D031) proves that only Q can close using the supplied edge set, since the first edge fixes the direction.


<a id="rotate"></a>
## 8    A four-vertex membership example

### Take the complete graph on 0, 1, 2, 3

List the vertices in this order and supply Q = [0, 1, 2, 3]. Each degree is three. The first two entries must remain 0, 1. Only index 1 is a legal pivot, so it is its own mirror. Rotating there gives [0, 1, 3, 2]. This path also closes and its last vertex has the same unique pivot.

### Which name is zero?

```lean
def name (x : Instance) (a : Port) :=
  if a = origin x then zeroVertex (width x) else raw x a
```

The port (Q, 1) is the origin [D164](#D164). For four vertex entries, [D066](#D066) gives 1 + 16 + 4 = 21 bits. All 21 are zero at the origin. A string purporting to give this port its ordinary name fails the re-encoding check [D287](#D287). Both neighbors fix malformed strings, leaving them isolated.

### Name the opposite leaf

```lean
def raw (x : Instance) (a : Port) : List Bool :=
  true :: (certificate (G x).vertices a.1 ++
    padBits (m x) (List.replicate a.2 true))
```

For ([0, 1, 3, 2], 1) the bits in groups are 1 / 0000 1000 1110 1100 / 1000. The leading bit marks an ordinary name. The row weights are 0, 1, 3, 2. The first false bit of the final group occurs at index 1. [D069](#D069) recovers precisely the new path and pivot.

### Read the answer back

```lean
theorem answer {w : List Bool} (hw : leafRel width A B x w) :
    Another x (read x w).1
```

FourVertices.lean checks this example. The ports propose each other by rotation. Pairing proposes each port to itself, so the two names are leaves. The nonzero one decodes to a cycle using the new edges {1, 3} and {0, 2}. [D021](#D021) and [D022](#D022) give the general polynomial costs. [D010](#D010) reduces to the implicit graph, [D008](#D008) gives circuit LEAF, and [D023](#D023) states membership.


<a id="catalog"></a>
## 9    Using the declaration catalog

### Choose a starting point

Read [D001](#D001) for the list result, [D002](#D002) for the square certificate and [D005](#D005) for the quantitative reduction. [D006](#D006) strips away the promise types. [D009](#D009) asserts existence for every promised input. [D003](#D003) requires two higher degrees, while [D004](#D004) also allows degree three. A hard class containing cubic graphs does not settle the cubic problem.

### Read a declaration as a sentence

In a theorem, read the text after the colon as the claim. In a definition, the expression after the assignment sign gives the meaning. Braces around arguments let Lean infer them. A name can come from the surrounding section. In [D014](#D014), M is a pair of networks ([D045](#D045)) and z a normalized input ([D073](#D073)). In [D012](#D012), x is the input instance and p the path.

### Follow the links

Each entry gives its source file and line range. Teal names inside Lean point to entries identified among that declaration’s dependencies. See also includes implicit uses and field projections. Headings shorten the SmithOdd and SmithOdd.Short prefixes. A field is printed in the context of its parent structure. The index uses these shortened names.

### What the walk includes

Lean starts with 33 declarations and follows types and definition bodies breadth first. It inspects constructor types and skips theorem proofs. Generated auxiliaries and constructors are grouped with their declarations. Further proof lemmas are available in the Lean project. The 747 project entries are followed by the first 34 CSLib Frontier entries. Other library dependencies stop the walk.

### What was checked

Lean computed the axiom dependencies of all 33 starting declarations. Only propext, Classical.choice and Quot.sound occur. This check concerns the formal declarations. The prose is a reading aid, and the example calculations are illustrations. The inventory and build instructions accompany this guide.

## The 33 starting declarations

<a id="D001"></a>
### D001   list_corollary

Completeness.lean   34–38

```lean
theorem list_corollary :
    SearchComplete @PPA encSMITH ListAnswer ∧
      SearchComplete @PPA StrictHubs.enc StrictHubs.plain
```

**Mathematics**  Odd-degree SMITH is PPA-complete with ordinary lists as answers, even on the strict two-hub subclass.

**Reading Lean**  The conjunction gives separate completeness results. Both use ListAnswer, the second by restriction to inputs with two adjacent vertices of equal odd degree above three.

[D034](#D034)  [D035](#D035)  [D036](#D036)  [D037](#D037)  [D038](#D038)  [D039](#D039)  [F16](#F16)  [F17](#F17)

<a id="D002"></a>
### D002   SMITH_odd_ppaComplete

Completeness.lean   11–12

```lean
theorem SMITH_odd_ppaComplete : SearchComplete @PPA encSMITH SMITH_odd
```

**Mathematics**  Odd-degree SMITH is PPA-complete with square-length answer strings.

**Reading Lean**  SearchComplete combines membership and hardness for the same instance encoding and answer relation. The list version follows by changing representations.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [F16](#F16)  [F17](#F17)

<a id="D003"></a>
### D003   StrictHubs.ppaComplete

StrictHubs.lean   64–65

```lean
theorem ppaComplete : SearchComplete @PPA enc problem
```

**Mathematics**  Completeness persists when exactly two adjacent vertices have the same odd degree greater than three and every other degree is three.

**Reading Lean**  Input carries this promise as a proof. The relation still accepts square-length answers.

[D037](#D037)  [D038](#D038)  [D041](#D041)  [F16](#F16)  [F17](#F17)

<a id="D004"></a>
### D004   TwoHubs.ppaComplete

Completeness.lean   30–31

```lean
theorem ppaComplete : SearchComplete @PPA enc Problem
```

**Mathematics**  Completeness also holds for the weaker two-hub promise allowing degree three at the distinguished vertices.

**Reading Lean**  The existential in Shape allows both degrees to be three. This distinction matters for the cubic open question.

[D042](#D042)  [D043](#D043)  [D044](#D044)  [F16](#F16)  [F17](#F17)

<a id="D005"></a>
### D005   Geometry.main

MainTheorem.lean   20–37

```lean
theorem main :
    ∃ (M : Networks) (B : Input → Instance) (D : Input × List ℕ → List Bool),
      B = build M ∧ D = decode M ∧
      ComputableInPolyTime B encLeaf encSMITH ∧
      ComputableInPolyTime D (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, let p := Tape.size M (Undirected.normalize a)
            let G := (B a).val.1
            G.vertices.Nodup ∧ G.vertices.length ≤ 1040*p ∧ G.induced.edgeFinset.card ≤ 1820*p ∧
            ∃ d, Odd d ∧ 108*p ≤ d ∧ Hubs G d) ∧
      (∀ k, ∃ a, ∃ d > k, Odd d ∧ Hubs (B a).val.1 d) ∧
      (∀ a, ∃ q, SmithOdd.Another (B a) q) ∧
      (∀ a q, IsTour (B a).val.1 q →
        tourEdges q ≠ tourEdges (B a).val.2 → Leaf a (D (a,q)))
```

**Mathematics**  A polynomial-time builder and decoder reduce LEAF to odd-degree SMITH with linear size in the tape parameter and unbounded common hub degree.

**Reading Lean**  Read the conjunction from top to bottom. B and D are the concrete functions for a single network choice. The bounds concern the normalized tape. The last clause covers every valid second tour.

[D034](#D034)  [D035](#D035)  [D045](#D045)  [D046](#D046)  [D047](#D047)  [D048](#D048)  [D049](#D049)  [D050](#D050)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [D054](#D054)  [D055](#D055)  [F03](#F03)  [F11](#F11)  [F12](#F12)  [F14](#F14)  [F15](#F15)  [F21](#F21)  [F29](#F29)

<a id="D006"></a>
### D006   SmithReduction.leaf_to_odd_smith

RawStatement.lean   221–246

```lean
theorem leaf_to_odd_smith :
    ∃ (build : Input → Output) (decode : Input × List ℕ → List Bool),
      PolyTime build encodeInput encodeOutput ∧
      PolyTime decode (encProd encodeInput (encList encNat)) encBits ∧
      (∀ a, shape (build a).1 ∧ tour (build a).1 (build a).2) ∧
      (∀ a, ∃ p, another (build a) p) ∧
      (∀ a p, another (build a) p → solves a (decode (a, p)))
```

**Mathematics**  There is a polynomial-time reduction between problems stated entirely with raw lists, functions and graph predicates.

**Reading Lean**  The functions are chosen before the input. The output satisfies the graph promise and comes with a tour. A second one exists, and any such answer decodes to a solution. This isolates the hardness construction.

[D056](#D056)  [D057](#D057)  [D058](#D058)  [D059](#D059)  [D060](#D060)  [D061](#D061)  [D062](#D062)  [D063](#D063)  [D064](#D064)  [D065](#D065)

<a id="D007"></a>
### D007   Geometry.leaf_reduces

ShortComplete.lean   35–37

```lean
theorem leaf_reduces : SearchReducible encLeaf encSMITH Leaf SMITH_odd
```

**Mathematics**  LEAF reduces to odd-degree SMITH.

**Reading Lean**  SearchReducible bundles the polynomial-time map on instances with the polynomial-time way back on solutions. Here the target uses square-length answers.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [F02](#F02)  [F15](#F15)  [F19](#F19)  [F21](#F21)

<a id="D008"></a>
### D008   Rotate.to_circuit_leaf

Membership.lean   20–21

```lean
theorem to_circuit_leaf : SearchReducible encSMITH encLeaf SMITH_odd Leaf
```

**Mathematics**  Odd-degree SMITH reduces to circuit LEAF.

**Reading Lean**  This is the membership direction. The path search is first expressed with two neighbor functions, which are then compiled into circuits.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [F02](#F02)  [F15](#F15)  [F19](#F19)  [F21](#F21)

<a id="D009"></a>
### D009   another_tour

Membership.lean   29–31

```lean
theorem another_tour (x : Instance) : ∃ p, Another x p
```

**Mathematics**  Every promised input admits another Hamiltonian cycle.

**Reading Lean**  The existential returns a vertex list whose unordered edges differ from those of the supplied tour. It gives no time bound for finding the list.

[D034](#D034)  [D054](#D054)

<a id="D010"></a>
### D010   Rotate.reduction

Membership.lean   13–18

```lean
theorem reduction : SearchReducible encSMITH encSMITH SMITH_odd (leafRel width A B)
```

**Mathematics**  The path-rotation search reduces SMITH to an implicit graph of maximum degree two.

**Reading Lean**  The intermediate problem still takes a SMITH instance. Width and the two functions describe a LEAF graph specific to that instance.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [D066](#D066)  [D067](#D067)  [D068](#D068)  [F19](#F19)  [F24](#F24)

<a id="D011"></a>
### D011   Rotate.answer

PathLeaf.lean   101–120

```lean
theorem answer {w : List Bool} (hw : leafRel width A B x w) :
    Another x (read x w).1
```

**Mathematics**  Every solution of the intermediate search yields a different Hamiltonian cycle.

**Reading Lean**  The first component of the decoded port is the path. The pivot is useful in the proof but absent from the answer.

[D034](#D034)  [D054](#D054)  [D066](#D066)  [D067](#D067)  [D068](#D068)  [D069](#D069)  [F24](#F24)

<a id="D012"></a>
### D012   Rotate.parity

PivotCount.lean   19–75

```lean
theorem parity (hp : Path x p) : (pivots x p).length % 2 = 1 ↔ closes x p
```

**Mathematics**  The number of legal rotations of a rooted Hamiltonian path is odd exactly when the path closes.

**Reading Lean**  Count the neighbors of its last vertex, omitting the predecessor and also the first vertex if adjacent. The odd degree assumption gives the equivalence.

[D034](#D034)  [D070](#D070)  [D071](#D071)  [D072](#D072)

<a id="D013"></a>
### D013   otherPathHard

PathMain.lean   51–56

```lean
theorem otherPathHard : SearchHard @PPA encKnown (OtherPathTape M)
```

**Mathematics**  Every PPA search relation reduces to finding a different successful tape.

**Reading Lean**  Read SearchHard from left to right. M supplies uniform networks. The relation on output strings is OtherPathTape M. No graph appears in the conclusion.

[D045](#D045)  [D073](#D073)  [D074](#D074)  [D075](#D075)  [F16](#F16)  [F18](#F18)

<a id="D014"></a>
### D014   path_exact

PathMain.lean   25–32

```lean
theorem path_exact {v : Setting} (hv : v 0 = false) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :
    PathOK M z v j loop s ↔
    j = 124 ∧ loop = false ∧
      (∀ i ≤ OddPath.T (Slots.commands M z).length, s i = omitEdge j i) ∧
    ∃ u, change z.val u true false ∧
      Pairing.Net.bits v 0 (Tape.size M z) = publicTape M z u
```

**Mathematics**  A free hole succeeds exactly at position 124 with the prescribed omissions and a tape deleted at the public test.

**Reading Lean**  The equivalence determines the hole, rules out the loop, constrains s only through the end, and exhibits u. The two literals true and false give code 10. Existence alone would leave room for extra tapes.

[D045](#D045)  [D046](#D046)  [D049](#D049)  [D073](#D073)  [D076](#D076)  [D077](#D077)  [D078](#D078)  [D079](#D079)  [D080](#D080)  [D081](#D081)  [D082](#D082)  [D083](#D083)  [D084](#D084)  [D085](#D085)  [D086](#D086)

<a id="D015"></a>
### D015   Geometry.graph_exact

ShortComplete.lean   17–20

```lean
theorem graph_exact (z : Known) (d : Hub.Code) :
    (state d).Valid (wires M z).layout ↔
      ∃ w, Accepted M z w ∧ state d = state (place M (z,w))
```

**Mathematics**  Valid graph states are exactly the encodings of accepted words.

**Reading Lean**  The equality is between interpreted states. Many edge lists can describe the same missing edges.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D090](#D090)  [D091](#D091)  [D092](#D092)  [D093](#D093)  [D094](#D094)

<a id="D016"></a>
### D016   Geometry.marked_equiv

ShortComplete.lean   22–23

```lean
noncomputable def marked_equiv (z : Known) :
    {u // goodLeaf z.val u} ≃ (realization M).markedEdges z := leafTours (diagram M) z
```

**Mathematics**  The true leaves correspond bijectively to marked Hamiltonian cycles in one copy.

**Reading Lean**  The right side records edge sets. Thus reversing a tour or moving its start does not multiply the count. The left side includes the known leaf.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D095](#D095)  [D096](#D096)  [D097](#D097)  [D098](#D098)  [D099](#D099)

<a id="D017"></a>
### D017   Geometry.doubled_equiv

PairedTours.lean   121–131

```lean
noncomputable def doubled_equiv (M : Networks) (z : Known) :
    cycles (outputGraph M z) ≃ {u // goodLeaf z.val u} × {u // goodLeaf z.val u} :=
  let X := (family M).input z
  let e : markedCycles X.M ≃ {u // goodLeaf z.val u} :=
    (Equiv.subtypeEquivRight (fun _ => by
      constructor
      · rintro ⟨p,hp,hm,he⟩
        exact ⟨p,⟨hp,hm⟩,he⟩
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp.1,hp.2,he⟩)).trans (marked_equiv M z).symm
  X.splice_equiv.trans (Equiv.prodCongr e e)
```

**Mathematics**  Hamiltonian cycles of the final graph correspond bijectively to ordered pairs of true leaves.

**Reading Lean**  The splice separates the labeled sides. The proof transports the single-copy correspondence on both factors. Noncomputable permits a mathematical inverse here. The efficient decoder is proved separately.

[D016](#D016)  [D045](#D045)  [D046](#D046)  [D052](#D052)  [D055](#D055)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D089](#D089)  [D095](#D095)  [D096](#D096)  [D097](#D097)  [D100](#D100)  [D101](#D101)  [D102](#D102)  [D103](#D103)  [D104](#D104)  [D105](#D105)  [D106](#D106)  [D107](#D107)  [D108](#D108)  [D109](#D109)  [D110](#D110)  [D111](#D111)  [D112](#D112)

<a id="D018"></a>
### D018   Geometry.full_test

FullPassive.lean   76–81

```lean
theorem full_test {a : ℕ} {v : Move} {b : ℕ → Bool}
    (hv : (frame M z).Hole a v) (hd : v.Valid (board M z))
    (hr : v.ring = 0) (hb : b 0 = true) :
    (frame M z).Test (blockGraph M z) a (state ((frame M z).write a v b)).missing ↔
      a = publicEnd M z ∧ v = publicMove ∧ Accepted M z ((markers M z).map (fun i => !b i))
```

**Mathematics**  With the hole in ring zero and its bit fixed, the connectivity test forces the public opening and acceptance of the recovered word, and conversely.

**Reading Lean**  The hypotheses describe a compatible opening and a normalized representation. Negation converts physical ring bits back into tape bits.

[D045](#D045)  [D073](#D073)  [D091](#D091)  [D092](#D092)  [D113](#D113)  [D114](#D114)  [D115](#D115)  [D116](#D116)  [D117](#D117)  [D118](#D118)  [D119](#D119)  [D120](#D120)  [D121](#D121)  [D122](#D122)  [D123](#D123)  [D124](#D124)  [D125](#D125)

<a id="D019"></a>
### D019   Geometry.openings

Openings.lean   74–110

```lean
theorem openings (M : Networks) (z : Known) : Openings M z (bridges M z)
```

**Mathematics**  Every marker and assignment of bits has an exposed local chain compatible with the bridge wiring.

**Reading Lean**  The Openings certificate lets the diagram proof apply local switch behavior inside the full graph.

[D045](#D045)  [D073](#D073)  [D126](#D126)  [D127](#D127)

<a id="D020"></a>
### D020   Geometry.decode_ok

DirectMaps.lean   66–71

```lean
theorem decode_ok (a : Input) (p : List ℕ) (ht : IsTour (build M a).val.1 p)
    (hne : tourEdges p ≠ tourEdges (build M a).val.2) : Leaf a (decode M (a,p))
```

**Mathematics**  Any second tour produced on input a decodes to a LEAF solution for a.

**Reading Lean**  The hypotheses express Hamiltonicity and genuine edge-set difference. No particular starting point or orientation is imposed.

[D045](#D045)  [D046](#D046)  [D047](#D047)  [D048](#D048)  [D051](#D051)  [D052](#D052)  [D055](#D055)  [F03](#F03)  [F15](#F15)

<a id="D021"></a>
### D021   Rotate.A_cost

RotationCost.lean   101–106

```lean
theorem A_cost : ComputableInPolyTime A encInput encBits
```

**Mathematics**  The rotation neighbor can be computed in polynomial time.

**Reading Lean**  The input encoding pairs an instance with a proposed port string. This cost includes legality checks.

[D034](#D034)  [D067](#D067)  [D128](#D128)  [F29](#F29)

<a id="D022"></a>
### D022   Rotate.B_cost

RotationCost.lean   108–111

```lean
theorem B_cost : ComputableInPolyTime B encInput encBits
```

**Mathematics**  Pairing pivots along a fixed path is polynomial-time computable.

**Reading Lean**  The same encoding is used for both neighbor functions, so the circuit compiler can take them together.

[D034](#D034)  [D068](#D068)  [D128](#D128)  [F29](#F29)

<a id="D023"></a>
### D023   SMITH_odd_mem_PPA

Membership.lean   25–27

```lean
theorem SMITH_odd_mem_PPA : SMITH_odd ∈ PPA encSMITH
```

**Mathematics**  Odd-degree SMITH belongs to PPA.

**Reading Lean**  Membership applies to a search relation at a specified input encoding. An efficient reduction to LEAF supplies this half of completeness.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [F16](#F16)

<a id="D024"></a>
### D024   Geometry.ppaHard

ShortComplete.lean   39–40

```lean
theorem ppaHard : PPAHardnessGoal
```

**Mathematics**  Odd-degree SMITH is PPA-hard.

**Reading Lean**  Unfold the named goal to see the universal quantification over problems in PPA. The reduction from LEAF supplies the key instance.

[D129](#D129)

<a id="D025"></a>
### D025   Plain.check_iff

PlainTour.lean   25–31

```lean
theorem check_iff (x : Instance) (w : List Bool) : ListAnswer x w ↔ check (x,w) = true
```

**Mathematics**  The executable list-answer checker recognizes precisely the intended relation.

**Reading Lean**  The equivalence connects a proposition containing an existential list to a Boolean computation. Re-encoding rules out noncanonical strings.

[D034](#D034)  [D036](#D036)  [D130](#D130)

<a id="D026"></a>
### D026   Plain.bound

PlainTour.lean   52–61

```lean
theorem bound (x : Instance) (w : List Bool) (h : ListAnswer x w) :
    w.length ≤ (encSMITH x).length
```

**Mathematics**  A valid list answer uses at most as many bits as the encoded input.

**Reading Lean**  The tours permute the same labels. The input already includes the supplied tour, paying for the length of its replacement.

[D034](#D034)  [D035](#D035)  [D036](#D036)

<a id="D027"></a>
### D027   Geometry.counts

EdgeCount.lean   64–68

```lean
theorem counts : (outputGraph M z).vertices.length = 2 * (r M z + f M z + 1) ∧
    (outputGraph M z).vertices.Nodup ∧
    (outputGraph M z).induced.edgeFinset.card = 3*r M z+4*f M z+1
```

**Mathematics**  The doubled graph has 2(r + f + 1) distinct vertices and 3r + 4f + 1 edges.

**Reading Lean**  The first count uses the vertex list, the middle clause excludes repetitions, and the last uses the underlying simple graph.

[D045](#D045)  [D073](#D073)  [D101](#D101)  [D131](#D131)  [D132](#D132)  [F11](#F11)  [F12](#F12)  [F14](#F14)

<a id="D028"></a>
### D028   Geometry.degrees

EdgeCount.lean   61–62

```lean
theorem degrees : Hubs (outputGraph M z) (f M z+1)
```

**Mathematics**  Both hubs have degree f + 1. They are adjacent and all remaining degrees are three.

**Reading Lean**  The graph predicate records their locations existentially. The formula counts surviving spokes and the new linking edge.

[D045](#D045)  [D053](#D053)  [D073](#D073)  [D101](#D101)  [D132](#D132)

<a id="D029"></a>
### D029   Geometry.unbounded

ArbitraryDegree.lean   32–38

```lean
theorem unbounded (M : Networks) (k : ℕ) :
    ∃ a : Input, ∃ d > k, Odd d ∧ Hubs (build M a).val.1 d
```

**Mathematics**  The common odd degree exceeds every prescribed bound on a suitable input.

**Reading Lean**  Fix the networks and a threshold first, then choose the instance. This is unboundedness across instances.

[D045](#D045)  [D046](#D046)  [D047](#D047)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [F03](#F03)

<a id="D030"></a>
### D030   Rotate.odd_iff

PathLeaf.lean   43–62

```lean
theorem odd_iff (ha : legal x a) :
    hasOddDegree A B x (name x a) = true ↔ pair x a = a
```

**Mathematics**  A legal port has odd degree precisely when the local pairing fixes it.

**Reading Lean**  Rotation always gives one neighbor. A second distinct neighbor occurs exactly when the pivot has a different partner.

[D034](#D034)  [D067](#D067)  [D068](#D068)  [D133](#D133)  [D134](#D134)  [D135](#D135)  [D136](#D136)  [F23](#F23)

<a id="D031"></a>
### D031   Rotate.canonical

PathLeaf.lean   68–99

```lean
theorem canonical (hp : Path x p) (ht : IsTour (G x) p)
    (he : tourEdges p = tourEdges (Q x)) : p = Q x
```

**Mathematics**  A rooted Hamiltonian path using the supplied cycle's edges must be the supplied list itself.

**Reading Lean**  Fixing the first two entries breaks cyclic and reversal symmetries. Excluding the origin therefore excludes every representation of the known cycle.

[D034](#D034)  [D052](#D052)  [D055](#D055)  [D070](#D070)  [D137](#D137)  [D138](#D138)

<a id="D032"></a>
### D032   Geometry.size_formula

Dimensions.lean   80–83

```lean
theorem size_formula :
    r M z = 2 * L M z + 3 + 34 * Tape.size M z + 8 * ((reads M z).length - Tape.size M z) ∧
    f M z + 4 * Tape.size M z = r M z + 1
```

**Mathematics**  Ring and auxiliary counts are explicit functions of the command, tape and read counts.

**Reading Lean**  Each tape cell contributes 34 positions before repeated reads. Each extra read adds eight. The second equality expresses f without subtraction.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D131](#D131)  [D132](#D132)  [D139](#D139)  [D140](#D140)

<a id="D033"></a>
### D033   Geometry.commands_eq

Dimensions.lean   21–22

```lean
theorem commands_eq : L M z = 39 * Tape.size M z + 95 * width z.val + 47
```

**Mathematics**  The command list has length 39p + 95d + 47 for p tape cells and width d.

**Reading Lean**  This identity measures a compiled program. The input bit length and program length are different quantities.

[D045](#D045)  [D046](#D046)  [D049](#D049)  [D073](#D073)  [D084](#D084)  [D139](#D139)  [D141](#D141)

## Dependency depth 1

<a id="D034"></a>
### D034   Instance

Problem.lean   35–36

```lean
abbrev Instance := {x : Graph × List ℕ // AllOdd x.1 ∧ IsTour x.1 x.2}
```

**Mathematics**  A SMITH input is an odd-degree graph with a specified Hamiltonian cycle.

**Reading Lean**  The subtype pairs the data with proofs of both promises. Its value projection retrieves the graph and list.

[D051](#D051)  [D052](#D052)  [F03](#F03)

<a id="D035"></a>
### D035   encSMITH

Problem.lean   41–46

```lean
def encSMITH : Instance ↪ List Bool where
  toFun x := encRaw x.val
  inj' := by
    intro x y h
    exact Subtype.ext (encRaw.injective h)
```

**Mathematics**  Encode the graph and supplied tour together.

**Reading Lean**  Subtype extensionality says identical data suffice for equality of promised inputs.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D142](#D142)  [F03](#F03)

<a id="D036"></a>
### D036   ListAnswer

HubVerifier.lean   63

```lean
def ListAnswer (x : Instance) (w : List Bool) := ∃ p, Another x p ∧ w = Double.encTour p
```

**Mathematics**  The answer string is the ordinary encoding of a second tour.

**Reading Lean**  The existential supplies a list. The equality requires this precise representation, down to the last bit.

[D034](#D034)  [D054](#D054)  [D143](#D143)

<a id="D037"></a>
### D037   StrictHubs.Input

StrictHubs.lean   9

```lean
abbrev Input := {x : Instance // ∃ d > 3, Odd d ∧ Hubs x.val.1 d}
```

**Mathematics**  Restrict the input to two adjacent exceptional vertices of common odd degree above three.

**Reading Lean**  The outer subtype adds a proof about an already valid instance. The inner predicate fixes all other degrees.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [F03](#F03)

<a id="D038"></a>
### D038   StrictHubs.enc

StrictHubs.lean   10–12

```lean
def enc : Input ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)
```

**Mathematics**  Encode a strict input like an ordinary instance.

**Reading Lean**  The extra promise changes the domain while leaving every bit intact.

[D034](#D034)  [D035](#D035)  [D037](#D037)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [F03](#F03)

<a id="D039"></a>
### D039   StrictHubs.plain

StrictHubs.lean   14

```lean
def plain (x : Input) := ListAnswer x.val
```

**Mathematics**  Accept ordinary list answers on the strict subclass.

**Reading Lean**  The projection forgets the extra promise. The resulting function still awaits a string.

[D034](#D034)  [D036](#D036)  [D037](#D037)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [F03](#F03)

<a id="D040"></a>
### D040   SMITH_odd

Problem.lean   51–54

```lean
def SMITH_odd (x : Instance) (w : List Bool) : Prop :=
  w.length = x.val.1.vertices.length ^ 2 ∧
    Another x (Graph.decodeVertexList x.val.1.vertices w)
```

**Mathematics**  Accept a square-length string if its decoded list is another tour.

**Reading Lean**  The square uses the length of the listed vertices. The condition is on the decoded list, so strings need not be canonical list encodings.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D054](#D054)  [F03](#F03)  [F07](#F07)  [F14](#F14)

<a id="D041"></a>
### D041   StrictHubs.problem

StrictHubs.lean   13

```lean
def problem (x : Input) := SMITH_odd x.val
```

**Mathematics**  Use square-length certificates under the strict promise.

**Reading Lean**  Partial application leaves the answer as the remaining argument.

[D034](#D034)  [D037](#D037)  [D040](#D040)  [D051](#D051)  [D052](#D052)  [D053](#D053)  [F03](#F03)

<a id="D042"></a>
### D042   TwoHubs.Restricted

HubPromise.lean   16

```lean
abbrev Restricted := {x : Instance // Shape x.val.1}
```

**Mathematics**  Take the subclass satisfying the weaker shape condition.

**Reading Lean**  The instance already ensures odd degrees. The designated pair may also be cubic.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D144](#D144)  [F03](#F03)

<a id="D043"></a>
### D043   TwoHubs.enc

HubPromise.lean   18–20

```lean
def enc : Restricted ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)
```

**Mathematics**  Encode a weakly restricted input by its ordinary SMITH encoding.

**Reading Lean**  The value projection erases the shape proof.

[D034](#D034)  [D035](#D035)  [D042](#D042)  [D051](#D051)  [D052](#D052)  [D144](#D144)  [F03](#F03)

<a id="D044"></a>
### D044   TwoHubs.Problem

HubPromise.lean   22

```lean
def Problem (x : Restricted) (w : List Bool) : Prop := SMITH_odd x.val w
```

**Mathematics**  Test a square-length answer on the underlying instance.

**Reading Lean**  This restricts the ordinary predicate to the domain with the weak promise.

[D034](#D034)  [D040](#D040)  [D042](#D042)  [D051](#D051)  [D052](#D052)  [D144](#D144)  [F03](#F03)

<a id="D045"></a>
### D045   Networks

ShortUniform.lean   47–49

```lean
structure Networks where
  left : LeftNet
  right : RightNet
```

**Mathematics**  A pair of uniform circuit families performs the two lookups.

**Reading Lean**  The two fields carry correctness and cost certificates via Uniform. The theorem short_program supplies such networks, so the universal binder M has concrete inhabitants.

[D145](#D145)  [D146](#D146)

<a id="D046"></a>
### D046   Undirected.Input

LeafSource.lean   24

```lean
abbrev Input := ℕ × CircuitCode × CircuitCode
```

**Mathematics**  A source instance gives a width and two proposal circuits.

**Reading Lean**  The nested product is right associated. The graph on all names stays implicit.

[F02](#F02)

<a id="D047"></a>
### D047   Geometry.build

DirectMaps.lean   10

```lean
def build (a : Input) : Instance := Double.build ((family M).input (Undirected.normalize a))
```

**Mathematics**  Normalize the source input, build the marked graph with its known route and double it.

**Reading Lean**  The result type Instance carries the proof that the builder meets the target promise.

[D034](#D034)  [D045](#D045)  [D046](#D046)  [D050](#D050)  [D073](#D073)  [D103](#D103)  [D104](#D104)  [D147](#D147)

<a id="D048"></a>
### D048   Geometry.decode

DirectMaps.lean   17–18

```lean
def decode (q : Input × List ℕ) : List Bool :=
  Undirected.recover (q.1,decodeKnown M (Undirected.normalize q.1,q.2))
```

**Mathematics**  Extract a word from the normalized construction and recover an answer to the original input.

**Reading Lean**  Keeping the original input allows the decoder to detect the case where zero was already an answer.

[D045](#D045)  [D046](#D046)  [D050](#D050)  [D073](#D073)  [D082](#D082)  [D148](#D148)  [D149](#D149)

<a id="D049"></a>
### D049   Tape.size

ShortPublic.lean   17

```lean
def size := T M z + spanR M z
```

**Mathematics**  The tape ends after the two stamped flags and the entire right side.

**Reading Lean**  T here is a tape address. It differs from OddPath.T, which counts positions on the root path.

[D045](#D045)  [D073](#D073)  [D150](#D150)  [D151](#D151)

<a id="D050"></a>
### D050   Undirected.normalize

LeafSource.lean   75–76

```lean
def normalize (a : Input) : Known :=
  if h : known a = true then ⟨a,h⟩ else edgeInstance
```

**Mathematics**  Use the given LEAF instance if zero is a leaf and a fixed single-edge instance otherwise.

**Reading Lean**  The dependent conditional packages a proof of the known-leaf property in either branch.

[D046](#D046)  [D073](#D073)  [D084](#D084)  [D152](#D152)

<a id="D051"></a>
### D051   AllOdd

Problem.lean   31–33

```lean
def AllOdd (G : Graph) : Prop :=
  ∀ v : {v // v ∈ G.vertices}, Odd (G.induced.degree v)
```

**Mathematics**  Every listed vertex has odd degree in the induced simple graph.

**Reading Lean**  The subtype ranges over listed labels. Repeated occurrences represent the same vertex.

[F03](#F03)  [F11](#F11)  [F12](#F12)  [F14](#F14)

<a id="D052"></a>
### D052   IsTour

Problem.lean   19–22

```lean
def IsTour (G : Graph) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ 3 ≤ p.length ∧
    (p : Cycle ℕ).Chain G.toSimpleGraph.Adj
```

**Mathematics**  A tour visits exactly the listed vertices once, has at least three entries and follows edges cyclically.

**Reading Lean**  Nodup excludes repetitions. Cycle.Chain checks the closing edge too.

[F03](#F03)  [F13](#F13)  [F14](#F14)

<a id="D053"></a>
### D053   Geometry.Hubs

EdgeCount.lean   7–10

```lean
def Hubs (G : Graph) (k : ℕ) :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = k ∧ G.induced.degree v = k ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3
```

**Mathematics**  Some adjacent pair has degree k at both ends, with every other vertex cubic.

**Reading Lean**  Simple adjacency forces distinct endpoints. The theorem using this predicate constrains k separately.

[F03](#F03)  [F11](#F11)  [F12](#F12)  [F14](#F14)

<a id="D054"></a>
### D054   Another

Problem.lean   48–49

```lean
def Another (x : Instance) (p : List ℕ) : Prop :=
  IsTour x.val.1 p ∧ tourEdges p ≠ tourEdges x.val.2
```

**Mathematics**  A second tour must change the unordered edge set.

**Reading Lean**  This excludes rotation and reversal, even when they give unequal Lean lists.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D055](#D055)  [F03](#F03)

<a id="D055"></a>
### D055   tourEdges

Problem.lean   27–29

```lean
def tourEdges (p : List ℕ) : Finset (Sym2 ℕ) :=
  ((p.zip (p.drop 1 ++ p.take 1)).map (fun e => s(e.1, e.2))).toFinset
```

**Mathematics**  Collect unordered edges between consecutive labels, including last to first.

**Reading Lean**  Zip with the cyclic shift. Sym2 forgets orientation and toFinset forgets the order of edges.



<a id="D056"></a>
### D056   SmithReduction.Input

RawStatement.lean   43–44

```lean
abbrev Input := ℕ × Code × Code
```

**Mathematics**  A raw LEAF input comprises a bit width and two circuit descriptions.

**Reading Lean**  The right-associated product stores two circuits nominating potential neighbors.

[D153](#D153)

<a id="D057"></a>
### D057   SmithReduction.Output

RawStatement.lean   49–50

```lean
abbrev Output := GraphData × List ℕ
```

**Mathematics**  The raw output contains graph data and the supplied cycle.

**Reading Lean**  The theorem states validity separately since this product carries no promises.

[D062](#D062)

<a id="D058"></a>
### D058   SmithReduction.PolyTime

RawStatement.lean   81–85

```lean
def PolyTime {α β : Type} (f : α → β) (src : α ↪ List Bool) (dst : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f src dst t s
```

**Mathematics**  The function has a machine implementation with polynomial resource bounds.

**Reading Lean**  The embeddings specify what the machine reads and writes. The witnesses give uniform bounds.



<a id="D059"></a>
### D059   SmithReduction.encodeInput

RawStatement.lean   72–74

```lean
def encodeInput : Input ↪ List Bool :=
  encProd unary (encProd encodeCode encodeCode)
```

**Mathematics**  Combine a unary width with encodings of two circuits.

**Reading Lean**  The product mirrors the input type. Unary width charges for the entire vertex name.

[D056](#D056)  [D153](#D153)  [D154](#D154)  [D155](#D155)

<a id="D060"></a>
### D060   SmithReduction.encodeOutput

RawStatement.lean   76–79

```lean
def encodeOutput : Output ↪ List Bool :=
  encProd (encProd (encList encNat) (encList (encProd encNat encNat))) (encList encNat)
```

**Mathematics**  Encode vertex labels, ordered edge records and the given tour as lists.

**Reading Lean**  The product separates the lists. Graph semantics later forget edge orientation.

[D057](#D057)  [D062](#D062)

<a id="D061"></a>
### D061   SmithReduction.shape

RawStatement.lean   132–137

```lean
def shape (g : GraphData) : Prop :=
  (∀ v, Odd (degree g v)) ∧
  ∃ u v, (graph g).Adj u v ∧ degree g u = degree g v ∧
    ∀ x, x ≠ u → x ≠ v → degree g x = 3
```

**Mathematics**  All degrees are odd with an adjacent equal-degree pair and all other degrees three.

**Reading Lean**  This raw shape allows a cubic pair. The stronger bound belongs to the quantitative construction.

[D062](#D062)  [D156](#D156)  [D157](#D157)

<a id="D062"></a>
### D062   SmithReduction.GraphData

RawStatement.lean   46–47

```lean
abbrev GraphData := List ℕ × List (ℕ × ℕ)
```

**Mathematics**  Present a graph by vertex and edge lists.

**Reading Lean**  Natural numbers label endpoints. The simple graph interpretation imposes the graph conventions.



<a id="D063"></a>
### D063   SmithReduction.tour

RawStatement.lean   139–143

```lean
def tour (g : GraphData) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ g.1) ∧ 3 ≤ p.length ∧
    (p : Cycle ℕ).Chain (simple g).Adj
```

**Mathematics**  A raw tour enumerates the listed vertices once and follows edges around the cycle.

**Reading Lean**  The length guard eliminates degenerate cycles. The chain is cyclic despite the linear presentation.

[D062](#D062)  [D158](#D158)

<a id="D064"></a>
### D064   SmithReduction.another

RawStatement.lean   149–151

```lean
def another (b : Output) (p : List ℕ) : Prop :=
  tour b.1 p ∧ edges p ≠ edges b.2
```

**Mathematics**  A replacement tour must change the unordered edges.

**Reading Lean**  The projections retrieve the graph and supplied tour from the output pair.

[D057](#D057)  [D062](#D062)  [D063](#D063)  [D159](#D159)

<a id="D065"></a>
### D065   SmithReduction.solves

RawStatement.lean   115–118

```lean
def solves (a : Input) (u : List Bool) : Prop :=
  u.length = a.1 ∧ (isLeaf a u == decide (u ≠ List.replicate a.1 false)) = true
```

**Mathematics**  A legal answer has the requested width and is either a nonzero leaf or zero when zero fails to be a leaf.

**Reading Lean**  The Boolean equality makes leaf status agree with being nonzero. This gives totality without an input promise.

[D056](#D056)  [D153](#D153)  [D160](#D160)

<a id="D066"></a>
### D066   Rotate.width

PathCode.lean   12

```lean
def width (x : Instance) := m x ^ 2 + m x + 1
```

**Mathematics**  A port name has one tag bit, a square array for the path and one row for the pivot.

**Reading Lean**  The sum gives the common width for both neighbors.

[D034](#D034)  [D161](#D161)

<a id="D067"></a>
### D067   Rotate.A

PathLeaf.lean   19

```lean
def A := step (fun _ => flip)
```

**Mathematics**  The first neighbor rotates the path at the named pivot.

**Reading Lean**  The anonymous function ignores the instance after the wrapper checks validity.

[D034](#D034)  [D162](#D162)  [D163](#D163)

<a id="D068"></a>
### D068   Rotate.B

PathLeaf.lean   20

```lean
def B := step pair
```

**Mathematics**  The second neighbor pairs pivots of the same path.

**Reading Lean**  Passing pair to step gives the same behavior on invalid strings.

[D034](#D034)  [D136](#D136)  [D162](#D162)

<a id="D069"></a>
### D069   Rotate.read

PathCode.lean   18–21

```lean
def read (x : Instance) (w : List Bool) : Port :=
  if w = zeroVertex (width x) then origin x else
    (Graph.decodeVertexList (G x).vertices (w.tail.take (m x ^ 2)),
      (w.tail.drop (m x ^ 2)).idxOf false)
```

**Mathematics**  Decode zero specially and split other names into path and pivot.

**Reading Lean**  This total parser is followed by a guard checking the resulting port has that name.

[D034](#D034)  [D066](#D066)  [D133](#D133)  [D137](#D137)  [D161](#D161)  [D164](#D164)  [F07](#F07)  [F14](#F14)  [F28](#F28)

<a id="D070"></a>
### D070   Rotate.Path

Rotation.lean   13–18

```lean
structure Path (x : Instance) (p : List ℕ) : Prop where
  nodup : p.Nodup
  mem : ∀ v, v ∈ p ↔ v ∈ (G x).vertices
  len : 3 ≤ p.length
  first : p.take 2 = (Q x).take 2
  chain : p.IsChain (G x).toSimpleGraph.Adj
```

**Mathematics**  A rooted Hamiltonian path visits every vertex once, starts with the given directed edge and has at least three vertices.

**Reading Lean**  IsChain checks successive pairs only. A separate predicate tests the wraparound edge.

[D034](#D034)  [D137](#D137)  [D138](#D138)  [F13](#F13)  [F14](#F14)

<a id="D071"></a>
### D071   Rotate.pivots

Rotation.lean   21–23

```lean
def pivots (x : Instance) (p : List ℕ) :=
  (List.range p.length).filter fun i =>
    decide (1 ≤ i) && decide (i+2 < p.length) && (G x).adjBool (last p) (p.getD i 0)
```

**Mathematics**  Pivots are internal neighbors of the last vertex other than its predecessor.

**Reading Lean**  The zero-based lower bound preserves the initial edge. The upper bound ensures a nontrivial reversal.

[D034](#D034)  [D137](#D137)  [D165](#D165)  [F04](#F04)

<a id="D072"></a>
### D072   Rotate.closes

Rotation.lean   20

```lean
def closes (x : Instance) (p : List ℕ) := (G x).toSimpleGraph.Adj (last p) (p.getD 0 0)
```

**Mathematics**  The path closes if its last vertex is adjacent to its first.

**Reading Lean**  The default value makes indexing total. Legal paths always supply the entry.

[D034](#D034)  [D137](#D137)  [D165](#D165)  [F13](#F13)

<a id="D073"></a>
### D073   Undirected.Known

LeafSource.lean   46

```lean
abbrev Known := {a : Input // known a = true}
```

**Mathematics**  The normalized domain consists of instances with zero a leaf.

**Reading Lean**  A subtype pairs an input with a proof. The projection .val forgets the proof. Normalization of other cases takes place earlier.

[D046](#D046)  [D084](#D084)

<a id="D074"></a>
### D074   Undirected.encKnown

LeafSource.lean   48–52

```lean
def encKnown : Known ↪ List Bool where
  toFun a := encLeaf a.val
  inj' := by
    intro x y h
    exact Subtype.ext (encLeaf.injective h)
```

**Mathematics**  Encode a normalized input by its underlying LEAF code.

**Reading Lean**  The injection proof uses injectivity of encLeaf and extensionality of subtypes. No bits are needed for the proof.

[D046](#D046)  [D073](#D073)  [D084](#D084)  [F02](#F02)  [F21](#F21)

<a id="D075"></a>
### D075   OtherPathTape

PathMain.lean   38

```lean
def OtherPathTape (w : Name) := PathTape M z w ∧ w ≠ publicTape M z (knownKey z)
```

**Mathematics**  A valid output is a successful tape other than the designated one.

**Reading Lean**  Inequality compares all bits. Canonicity makes a different tape certify a different leaf even when internal gate values are included.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D086](#D086)  [D166](#D166)  [D167](#D167)

<a id="D076"></a>
### D076   Pairing.Schedule.Setting

HubMachine.lean   14

```lean
abbrev Setting := ℕ → Bool
```

**Mathematics**  A setting assigns a Boolean to every natural address.

**Reading Lean**  Only a finite window is visible. Theorems fix address zero to false to provide constants.



<a id="D077"></a>
### D077   PathOK

PathMain.lean   17–23

```lean
def PathOK (v : Setting) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :=
  let N := Slots.span M z
  let W := Slots.input M z
  let cmds := Slots.commands M z
  Visits.free (script M z) j ∧
    Success (pin N 0) (fun i => pin N (Pairing.target cmds i))
      (fun i => pins N (stateAt W cmds i)) cmds.length (pins N (Slots.data M z v)) j loop s
```

**Mathematics**  A free hole succeeds when the path test passes against the supplied passive matching.

**Reading Lean**  Read the let bindings as the span, initial matching and command list. The last argument of pins is calculated directly from v. The predicate does not derive that matching from a tour.

[D045](#D045)  [D073](#D073)  [D076](#D076)  [D079](#D079)  [D080](#D080)  [D168](#D168)  [D169](#D169)  [D170](#D170)  [D171](#D171)  [D172](#D172)  [D173](#D173)  [D174](#D174)  [D175](#D175)  [D176](#D176)  [D177](#D177)  [D178](#D178)

<a id="D078"></a>
### D078   OddPath.T

PathPhysical.lean   12

```lean
def T (m : ℕ) := 2*m+2
```

**Mathematics**  The final path index for m commands is 2m + 2.

**Reading Lean**  Both endpoints count. There are T m + 1 path vertices.



<a id="D079"></a>
### D079   Pairing.Wire

Pairing.lean   11

```lean
abbrev Wire := ℕ × ℕ
```

**Mathematics**  One wire is a pair of natural labels.

**Reading Lean**  The ordered representation lets a command name its first endpoint even when edges are ultimately undirected.



<a id="D080"></a>
### D080   Slots.commands

ShortGlobal.lean   53

```lean
def commands := compile (input M z) (framed M z)
```

**Mathematics**  Compile the framed visits into concrete pair commands.

**Reading Lean**  Compilation starts at the instance-specific matching because some operations ask for a current mate.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D169](#D169)  [D179](#D179)  [D180](#D180)

<a id="D081"></a>
### D081   OddPath.omitEdge

OddPath.lean   18–19

```lean
def omitEdge (j i : ℕ) : Bool :=
  if i < j then decide (i%2 = 0) else decide (i%2 = 1)
```

**Mathematics**  The omitted edges alternate on both sides of j with opposite parity.

**Reading Lean**  Index i names the edge from i to i+1. At j both neighboring edges are kept when j is an interior even gap.



<a id="D082"></a>
### D082   Undirected.Name

LeafSource.lean   25

```lean
abbrev Name := List Bool
```

**Mathematics**  Names are finite bit strings.

**Reading Lean**  The list type does not enforce width. Record and circuit predicates supply length checks.



<a id="D083"></a>
### D083   change

ShortRecords.lean   58–59

```lean
def change (a : Input) (s : Name) (x y : Bool) :=
  publicSource a s x y ∧ ¬publicTarget a s x y
```

**Mathematics**  A change is a left record accepted just before deletion and rejected afterward.

**Reading Lean**  Conjunction and propositional negation specify the direction. This is where the dummy option disappears.

[D046](#D046)  [D082](#D082)  [D181](#D181)  [D182](#D182)

<a id="D084"></a>
### D084   Undirected.known

LeafSource.lean   32

```lean
def known (a : Input) : Bool := oddAt a (zeroVertex a.1)
```

**Mathematics**  Test whether zero has odd degree.

**Reading Lean**  At degree at most two this is precisely the promised leaf condition.

[D046](#D046)  [D183](#D183)  [F02](#F02)  [F28](#F28)

<a id="D085"></a>
### D085   Pairing.Net.bits

Net.lean   18

```lean
def bits (v : Setting) (o k : ℕ) := (window o k).map v
```

**Mathematics**  Read k successive bits after offset o.

**Reading Lean**  Mapping v over window preserves address order and excludes the offset.

[D076](#D076)  [D184](#D184)

<a id="D086"></a>
### D086   Tape.publicTape

ShortPublic.lean   19

```lean
def publicTape (s : Name) := leftTape M z s ++ (true :: zeroVertex (1 + tailR M z))
```

**Mathematics**  The public tape fixes the left side, chooses 10 and clears the rest.

**Reading Lean**  The leading true is x. The next zero is y. The remaining suffix contains the third bit, names and right gates.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D185](#D185)  [D186](#D186)  [F28](#F28)

<a id="D087"></a>
### D087   Hub.Code

HubState.lean   61

```lean
abbrev Code := ℕ × List (ℕ × ℕ)
```

**Mathematics**  A code selects a port and lists missing edges.

**Reading Lean**  The ordered records acquire undirected meaning through state.



<a id="D088"></a>
### D088   Hub.State.Valid

HubState.lean   20–22

```lean
def State.Valid (L : Layout) (r : State) : Prop :=
  r.port ∈ L.ports ∧ L.MatchingExcept r.missing (L.attach r.port) ∧
    L.CoreJoined r.port r.missing
```

**Mathematics**  A valid state selects an available port, omits a matching except at its attachment and leaves the core joined.

**Reading Lean**  The conjunction separates local degrees from global connectivity.

[D093](#D093)  [D121](#D121)  [D187](#D187)  [D188](#D188)  [D189](#D189)  [D190](#D190)  [D191](#D191)  [D192](#D192)

<a id="D089"></a>
### D089   Hub.Wiring.layout

HubGraph.lean   212–233

```lean
def layout : Layout where
  M := W.marked
  core := W.G.vertices.toFinset
  ports := W.P.toFinset
  mate := W.mate
  attach := W.attach
  start := List.mem_toFinset.mpr W.start
  hub_out := fun h => W.fresh (List.mem_toFinset.mp h)
  disjoint z hz hx := W.outside z (List.mem_toFinset.mp hz) (List.mem_toFinset.mp hx)
  declared x hx := (W.mem_expanded _).mpr (Or.inr (Or.inl (List.mem_toFinset.mp hx)))
  hub_neighbors := W.hub_neighbors
  mate_mem z hz := List.mem_toFinset.mpr (W.mate_mem z (List.mem_toFinset.mp hz))
  mate_ne z hz := W.mate_ne z (List.mem_toFinset.mp hz)
  mate_inv z hz := W.mate_inv z (List.mem_toFinset.mp hz)
  attach_mem z hz := List.mem_toFinset.mpr (W.attach_mem z (List.mem_toFinset.mp hz))
  port_neighbors _ hz := W.port_neighbors (List.mem_toFinset.mp hz)
  core_degree _ hx := W.core_degree (List.mem_toFinset.mp hx)
  vertices x hx := by
    rw [List.mem_toFinset,List.mem_toFinset]
    change x = W.h ∨ x ∈ W.P ∨ x ∈ W.G.vertices
    exact (W.mem_expanded x).mp hx |>.imp_right or_comm.mp
```

**Mathematics**  Extract the abstract layout from concrete wiring.

**Reading Lean**  The port and core lists become finite sets.

[D107](#D107)  [D187](#D187)  [D193](#D193)  [D194](#D194)  [D195](#D195)  [D196](#D196)  [D197](#D197)  [D198](#D198)  [D199](#D199)  [D214](#D214)  [D223](#D223)  [D224](#D224)  [D326](#D326)  [D329](#D329)  [D330](#D330)  [F14](#F14)

<a id="D090"></a>
### D090   Geometry.wires

FullPassive.lean   95

```lean
def wires := (coupled M z).wiring
```

**Mathematics**  Obtain physical wiring from the compiled diagram.

**Reading Lean**  The coupled construction supplies compatibility proofs.

[D045](#D045)  [D073](#D073)  [D115](#D115)  [D193](#D193)  [D200](#D200)  [D201](#D201)

<a id="D091"></a>
### D091   Hub.state

HubState.lean   64–65

```lean
def state (d : Code) : State :=
  ⟨d.1, (Graph.mk [] d.2).toSimpleGraph.Adj⟩
```

**Mathematics**  Interpret a code as a port and a symmetric missing-edge relation.

**Reading Lean**  Only the edge records matter to simple adjacency here.

[D087](#D087)  [D093](#D093)  [F03](#F03)  [F13](#F13)

<a id="D092"></a>
### D092   Accepted

ShortHard.lean   13–14

```lean
def Accepted (w : Name) := ∃ v : Setting, v 0 = false ∧
    bits v 0 (Tape.size M z) = w ∧ ∃ c ∈ Steps.run M z, c.target = 0 ∧ Steps.passes v c
```

**Mathematics**  A word is accepted if it is the visible tape of a setting with bit zero false and a passing center of target zero.

**Reading Lean**  The existential setting gives all cells. Reading the specified interval extracts the visible word.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D076](#D076)  [D082](#D082)  [D085](#D085)  [D202](#D202)  [D203](#D203)  [D204](#D204)  [D205](#D205)

<a id="D093"></a>
### D093   Hub.State

HubState.lean   14–18

```lean
structure State where
  port : ℕ
  missing : ℕ → ℕ → Prop
```

**Mathematics**  A state remembers the port and which core edges are absent.

**Reading Lean**  The second field is a predicate. State equality ignores list order.



<a id="D094"></a>
### D094   Geometry.place

PhaseIO.lean   32–33

```lean
def place (q : Known × Name) :=
  (frame M q.1).write (publicEnd M q.1) publicMove (flags M q.1 q.2)
```

**Mathematics**  Place a word on the frame with the public end, designated move and induced flags.

**Reading Lean**  The input contains the normalized instance and word. The output is a concrete code.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D115](#D115)  [D122](#D122)  [D123](#D123)  [D124](#D124)  [D206](#D206)

<a id="D095"></a>
### D095   goodLeaf

ShortIncidence.lean   224

```lean
def goodLeaf (a : Input) (u : Name) := u.length = a.1 ∧ oddAt a u = true
```

**Mathematics**  A true leaf has the right width and odd degree.

**Reading Lean**  This includes zero if it is a leaf, whereas a solution must then differ from zero.

[D046](#D046)  [D082](#D082)  [D183](#D183)  [F02](#F02)

<a id="D096"></a>
### D096   Layout.markedEdges

MarkedTapes.lean   52

```lean
def markedEdges := {E // ∃ p, (P.wires z).layout.Tour p ∧ tourEdges p = E}
```

**Mathematics**  Represent marked tours by their unordered edge sets.

**Reading Lean**  The existential list witnesses realizability without recording orientation.

[D045](#D045)  [D055](#D055)  [D073](#D073)  [D089](#D089)  [D109](#D109)  [D110](#D110)  [D207](#D207)

<a id="D097"></a>
### D097   Geometry.realization

ShortComplete.lean   12

```lean
def realization : Short.Layout M := layout (diagram M)
```

**Mathematics**  Interpret the diagram as a layout.

**Reading Lean**  The argument supplies the compatible links and local openings.

[D045](#D045)  [D099](#D099)  [D207](#D207)  [D208](#D208)

<a id="D098"></a>
### D098   Geometry.leafTours

Interface.lean   177–178

```lean
noncomputable def leafTours (z : Known) : {u // goodLeaf z.val u} ≃ (layout P).markedEdges z :=
  (leafTapes M z).trans ((layout P).bijection z)
```

**Mathematics**  Compose the leaf-to-tape and tape-to-cycle bijections.

**Reading Lean**  Equiv.trans identifies the intermediate types in the two steps.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D095](#D095)  [D096](#D096)  [D166](#D166)  [D208](#D208)  [D209](#D209)  [D210](#D210)  [D211](#D211)

<a id="D099"></a>
### D099   Geometry.diagram

ShortComplete.lean   11

```lean
def diagram (z : Known) : Diagram M z := assemble (links M z) (openings M z)
```

**Mathematics**  Build the diagram from links and local openings.

**Reading Lean**  Both certificates refer to the same networks and input.

[D019](#D019)  [D045](#D045)  [D073](#D073)  [D127](#D127)  [D209](#D209)  [D212](#D212)  [D213](#D213)

<a id="D100"></a>
### D100   Double.cycles

PairedTours.lean   9

```lean
def cycles (G : Graph) := {E // ∃ p, IsTour G p ∧ tourEdges p = E}
```

**Mathematics**  Represent Hamiltonian cycles by realized edge sets.

**Reading Lean**  The subtype forgets the list used as a witness.

[D052](#D052)  [D055](#D055)  [F03](#F03)

<a id="D101"></a>
### D101   Geometry.outputGraph

EdgeCount.lean   59

```lean
def outputGraph := ((family M).input z).M.doubled
```

**Mathematics**  Take the graph obtained by splicing the two marked copies.

**Reading Lean**  Project M before doubling to separate the graph from its known route.

[D045](#D045)  [D073](#D073)  [D103](#D103)  [D104](#D104)  [D106](#D106)  [D111](#D111)  [F03](#F03)

<a id="D102"></a>
### D102   Double.Input

DoublePoly.lean   21–26

```lean
structure Input where
  M : Marked
  p : List ℕ
  odd : AllOdd M.graph
  route : M.Route p
```

**Mathematics**  Doubling requires a marked graph, odd degrees and a known tour through the mark.

**Reading Lean**  The dependent fields certify properties of the preceding data.

[D051](#D051)  [D107](#D107)  [D214](#D214)  [D215](#D215)

<a id="D103"></a>
### D103   Hub.Family.input

HubReduction.lean   37

```lean
def input (x : α) : Double.Input := (F.wires x).input (F.initial x) (F.valid x)
```

**Mathematics**  Obtain a doubling input from the initial valid state.

**Reading Lean**  The family supplies a witness uniformly for each source input.

[D102](#D102)  [D216](#D216)  [D217](#D217)  [D218](#D218)  [D219](#D219)  [D220](#D220)

<a id="D104"></a>
### D104   Geometry.family

DirectMaps.lean   9

```lean
def family := (realization M).compiler.family
```

**Mathematics**  Extract the family of marked instances from the realization.

**Reading Lean**  Two projections pass through its compiler.

[D045](#D045)  [D073](#D073)  [D097](#D097)  [D216](#D216)  [D221](#D221)  [D222](#D222)

<a id="D105"></a>
### D105   Double.markedCycles

PairedTours.lean   10–11

```lean
def markedCycles (G : Marked) :=
  {E // ∃ p, IsTour G.graph p ∧ G.mark ∈ tourEdges p ∧ tourEdges p = E}
```

**Mathematics**  Keep only cycles containing the marked edge.

**Reading Lean**  Membership is checked on unordered edge sets.

[D052](#D052)  [D055](#D055)  [D107](#D107)  [D108](#D108)  [D214](#D214)

<a id="D106"></a>
### D106   Double.Input.M

DoublePoly.lean   23

```lean
M : Marked
```

**Mathematics**  Select the marked graph to splice.

**Reading Lean**  The other fields of Input refer to this graph.

[D102](#D102)  [D214](#D214)

<a id="D107"></a>
### D107   Double.Marked.graph

DoubleGraph.lean   50

```lean
graph : Graph
```

**Mathematics**  Forget the designated endpoints.

**Reading Lean**  The graph retains the marked edge as an ordinary edge.

[D214](#D214)  [F03](#F03)

<a id="D108"></a>
### D108   Double.Marked.mark

DoubleGraph.lean   61

```lean
def mark := s(M.u, M.v)
```

**Mathematics**  Form the unordered pair of marked endpoints.

**Reading Lean**  Sym2 identifies both orientations.

[D214](#D214)  [D223](#D223)  [D224](#D224)

<a id="D109"></a>
### D109   Hub.Layout.Tour

Hub.lean   78–81

```lean
structure Tour (p : List ℕ) : Prop where
  valid : IsTour L.M.graph p
  mark : Uses p L.M.u L.M.v
```

**Mathematics**  Require a Hamiltonian tour to use the marked edge.

**Reading Lean**  The two named fields are the validity and usage proofs.

[D052](#D052)  [D107](#D107)  [D187](#D187)  [D223](#D223)  [D224](#D224)  [D225](#D225)  [D226](#D226)

<a id="D110"></a>
### D110   Layout.wires

ShortAdapter.lean   14

```lean
wires : Known → Wiring
```

**Mathematics**  Assign concrete wiring to every normalized input.

**Reading Lean**  The function takes the known-leaf proof with the input.

[D045](#D045)  [D073](#D073)  [D193](#D193)  [D207](#D207)

<a id="D111"></a>
### D111   Double.Marked.doubled

DoubleGraph.lean   70–73

```lean
def doubled : Graph :=
  ⟨M.graph.vertices.map (tag false) ++ M.graph.vertices.map (tag true),
   (tag false M.u, tag true M.u) :: (tag false M.v, tag true M.v) ::
   (M.inside false ++ M.inside true)⟩
```

**Mathematics**  Label two copies separately, delete the marks and join corresponding endpoints.

**Reading Lean**  The Boolean tags distinguish the sides even when their chosen tours coincide.

[D107](#D107)  [D214](#D214)  [D223](#D223)  [D224](#D224)  [D227](#D227)  [D228](#D228)  [F03](#F03)  [F14](#F14)

<a id="D112"></a>
### D112   Double.Input.splice_equiv

PairedTours.lean   112–114

```lean
noncomputable def splice_equiv :
    cycles X.M.doubled ≃ markedCycles X.M × markedCycles X.M :=
  Equiv.ofBijective _ X.split_bijective
```

**Mathematics**  A doubled cycle splits uniquely into one marked cycle per side.

**Reading Lean**  The proved bijectivity supplies the inverse in this equivalence.

[D100](#D100)  [D102](#D102)  [D105](#D105)  [D106](#D106)  [D111](#D111)  [D229](#D229)  [D230](#D230)

<a id="D113"></a>
### D113   Hub.Move

HubPhases.lean   12–14

```lean
structure Move where
  ring : ℕ
  slot : ℕ
```

**Mathematics**  Locate a move by ring and slot.

**Reading Lean**  The data alone carry no legality proof.



<a id="D114"></a>
### D114   Geometry.Frame.Hole

HoleRules.lean   20–23

```lean
structure Hole (F : Frame) (a : ℕ) (v : Move) : Prop where
  port : a ∈ F.ends
  free : v.Free F.B
  label : v.label F.B = F.atCore a
```

**Mathematics**  A compatible hole is an available end whose attachment matches the free position.

**Reading Lean**  The label equality relates core numbering to ring coordinates.

[D113](#D113)  [D231](#D231)  [D232](#D232)  [D233](#D233)  [D234](#D234)  [D235](#D235)  [D236](#D236)

<a id="D115"></a>
### D115   Geometry.frame

OpenCore.lean   14–25

```lean
def frame (M : Networks) (z : Undirected.Known) : Frame where
  S := shape M z
  clear := by
    intro hm
    obtain ⟨i,hi,he⟩ := (marker_iff M z _).mp hm
    change mark M z i = R M z - 1 at he
    have := (mark_bound M z hi).2
    omega
  room a ha := by
    obtain ⟨i,hi,rfl⟩ := (marker_iff M z _).mp ha
    change 34 ≤ extent M z (mark M z i)
    rw [child_size M z hi,n]; omega
```

**Mathematics**  Construct the frame for the compiled instance.

**Reading Lean**  The structure fields package its shape and separation facts.

[D045](#D045)  [D073](#D073)  [D231](#D231)  [D237](#D237)  [D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D116"></a>
### D116   Hub.Move.Valid

HubPhases.lean   22–23

```lean
def Valid (d : Move) (B : Board) : Prop :=
  d.Free B ∧ (d.slot = 0 ∨ d.slot % 2 = 1)
```

**Mathematics**  A move is free and uses slot zero or an odd slot.

**Reading Lean**  The disjunction expresses two possible parity cases.

[D113](#D113)  [D233](#D233)  [D238](#D238)  [D239](#D239)

<a id="D117"></a>
### D117   Geometry.board

PhaseIO.lean   14

```lean
abbrev board := (frame M z).B
```

**Mathematics**  Take the board underlying the frame.

**Reading Lean**  The projection hides extra geometric information.

[D045](#D045)  [D073](#D073)  [D115](#D115)  [D234](#D234)  [D238](#D238)

<a id="D118"></a>
### D118   Hub.Move.ring

HubPhases.lean   13

```lean
ring : ℕ
```

**Mathematics**  Read the selected ring.

**Reading Lean**  The slot field chooses the location within it.

[D113](#D113)

<a id="D119"></a>
### D119   Geometry.Frame.Test

Unspliced.lean   12–15

```lean
def Test (W : Pairing.Wiring) (a : ℕ) (m : ℕ → ℕ → Prop) :=
  ∀ g t : Color ℕ, F.kept m g → Respects W t →
    (∀ x ∈ F.ends, t x = g (F.redirect a x)) →
    Within F.core.vertices g (g 0) ∧ Within (Network.ends W) t (g 0)
```

**Mathematics**  Every compatible coloring of retained core edges and wires is constant across both parts.

**Reading Lean**  The premise redirects the hole. The conclusion pins all colors to the core reference, expressing connectivity by a cut test.

[D231](#D231)  [D232](#D232)  [D240](#D240)  [D241](#D241)  [D242](#D242)  [D243](#D243)  [D244](#D244)  [D245](#D245)  [D246](#D246)  [D247](#D247)  [F14](#F14)

<a id="D120"></a>
### D120   Geometry.blockGraph

FullPassive.lean   74

```lean
def blockGraph := skeleton M z ++ bridges M z
```

**Mathematics**  Combine internal block edges with all bridges.

**Reading Lean**  List concatenation preserves both sources of wires.

[D045](#D045)  [D073](#D073)  [D127](#D127)  [D248](#D248)  [D249](#D249)

<a id="D121"></a>
### D121   Hub.State.missing

HubState.lean   18

```lean
missing : ℕ → ℕ → Prop
```

**Mathematics**  Test whether a given edge is omitted.

**Reading Lean**  The state field is a binary predicate on labels.

[D093](#D093)

<a id="D122"></a>
### D122   Geometry.Frame.write

RootMoves.lean   10–11

```lean
def write (F : Frame) (a : ℕ) (v : Move) (b : ℕ → Bool) : Code :=
  (port a,(v.write F.B b).2)
```

**Mathematics**  Write the chosen port and omitted edges.

**Reading Lean**  The move supplies the edge list, while the chosen end supplies the port.

[D087](#D087)  [D113](#D113)  [D231](#D231)  [D234](#D234)  [D250](#D250)  [D251](#D251)

<a id="D123"></a>
### D123   Geometry.publicEnd

PhaseIO.lean   15

```lean
def publicEnd := (board M z).pos 0 123
```

**Mathematics**  Fix slot 123 in ring zero as the public opening.

**Reading Lean**  The board converts these coordinates into a label.

[D045](#D045)  [D073](#D073)  [D117](#D117)  [D252](#D252)

<a id="D124"></a>
### D124   Geometry.publicMove

PhaseIO.lean   12

```lean
def publicMove : Move := ⟨0,123⟩
```

**Mathematics**  Fix the corresponding move.

**Reading Lean**  The constructor lists ring first and slot second.

[D113](#D113)

<a id="D125"></a>
### D125   Geometry.markers

MarkerIndex.lean   60

```lean
def markers := (Net.window 0 (Tape.size M z)).map (mark M z)
```

**Mathematics**  Enumerate the physical marker for each tape cell.

**Reading Lean**  Mapping over a window preserves the order needed for decoding.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D184](#D184)  [D253](#D253)

<a id="D126"></a>
### D126   Geometry.Openings

ActiveTest.lean   19–20

```lean
def Openings (D : Pairing.Wiring) :=
  ∀ i ∈ markers M z, ∀ b, ∃ e t x, Exposure M z D b i ((chain M z i).exterior e t x)
```

**Mathematics**  Every marker and flag assignment admits a compatible exposed exterior.

**Reading Lean**  The existential witnesses may depend on the marker and bit.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D240](#D240)  [D254](#D254)  [D255](#D255)  [D256](#D256)

<a id="D127"></a>
### D127   Geometry.bridges

Patch.lean   52

```lean
def bridges := ground M z ++ (ids M z).flatMap (harness M z)
```

**Mathematics**  Collect the ground wiring and each marker's harness.

**Reading Lean**  FlatMap concatenates the local edge lists.

[D045](#D045)  [D073](#D073)  [D248](#D248)  [D257](#D257)  [D258](#D258)  [D259](#D259)

<a id="D128"></a>
### D128   Rotate.encInput

RotationCost.lean   10

```lean
abbrev encInput := encProd encSMITH encBits
```

**Mathematics**  Pair the SMITH encoding with the port string.

**Reading Lean**  Both neighbor computations use this product.

[D034](#D034)  [D035](#D035)

<a id="D129"></a>
### D129   PPAHardnessGoal

LeafSource.lean   16

```lean
def PPAHardnessGoal : Prop := SearchHard @PPA encSMITH SMITH_odd
```

**Mathematics**  Require hardness for the square-length relation.

**Reading Lean**  The abbreviation fixes the class and the input encoding.

[D034](#D034)  [D035](#D035)  [D040](#D040)  [F16](#F16)  [F18](#F18)

<a id="D130"></a>
### D130   Plain.check

PlainTour.lean   21–23

```lean
def check (z : Instance × List Bool) : Bool :=
  let p := D.decode z.2
  decide (z.2 = Double.encTour p) && test z.1 p
```

**Mathematics**  Decode a tour, verify its exact re-encoding and test it.

**Reading Lean**  The first check rejects extra bits the decoder could discard.

[D034](#D034)  [D143](#D143)  [D260](#D260)  [D261](#D261)  [F31](#F31)

<a id="D131"></a>
### D131   Geometry.r

Dimensions.lean   18

```lean
def r := R M z + 1 + ((ids M z).map (n M z)).sum
```

**Mathematics**  Count the ring positions.

**Reading Lean**  A base contribution and the sum of lengths account for all rings.

[D045](#D045)  [D073](#D073)  [D259](#D259)  [D262](#D262)  [D263](#D263)

<a id="D132"></a>
### D132   Geometry.f

Dimensions.lean   19

```lean
def f := r M z + 1 - 4 * Tape.size M z
```

**Mathematics**  Define f by subtracting four per cell from r + 1.

**Reading Lean**  Natural subtraction truncates. The size identity verifies the exact balance.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D131](#D131)

<a id="D133"></a>
### D133   Rotate.Port

PathCode.lean   8

```lean
abbrev Port := List ℕ × ℕ
```

**Mathematics**  A port consists of a path and a pivot index.

**Reading Lean**  Legality is checked separately.



<a id="D134"></a>
### D134   Rotate.legal

PathCode.lean   9

```lean
def legal (x : Instance) (a : Port) : Prop := Path x a.1 ∧ a.2 ∈ pivots x a.1
```

**Mathematics**  A port is legal if the path is rooted and its index is a pivot.

**Reading Lean**  The two projections access the two data components.

[D034](#D034)  [D070](#D070)  [D071](#D071)  [D133](#D133)

<a id="D135"></a>
### D135   Rotate.name

PathCode.lean   16–17

```lean
def name (x : Instance) (a : Port) :=
  if a = origin x then zeroVertex (width x) else raw x a
```

**Mathematics**  Give the distinguished port the all-zero name.

**Reading Lean**  Every other port uses the ordinary tagged encoding.

[D034](#D034)  [D066](#D066)  [D133](#D133)  [D164](#D164)  [D264](#D264)  [F28](#F28)

<a id="D136"></a>
### D136   Rotate.pair

PathCode.lean   24

```lean
def pair (x : Instance) (a : Port) : Port := (a.1,mate (pivots x a.1) a.2)
```

**Mathematics**  Pair the pivot with its mirror in the list of pivots.

**Reading Lean**  The path remains unchanged.

[D034](#D034)  [D071](#D071)  [D133](#D133)  [D265](#D265)

<a id="D137"></a>
### D137   Rotate.G

Rotation.lean   9

```lean
def G (x : Instance) := x.val.1
```

**Mathematics**  Extract the input graph.

**Reading Lean**  The subtype value is a pair whose first component is the graph.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [F03](#F03)

<a id="D138"></a>
### D138   Rotate.Q

Rotation.lean   10

```lean
def Q (x : Instance) := x.val.2
```

**Mathematics**  Extract the given tour.

**Reading Lean**  The second component provides the reference orientation.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [F03](#F03)

<a id="D139"></a>
### D139   Geometry.L

Dimensions.lean   14

```lean
def L := (Slots.commands M z).length
```

**Mathematics**  Count compiled commands.

**Reading Lean**  Length counts repetitions as separate instructions.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D080](#D080)

<a id="D140"></a>
### D140   Geometry.reads

ReadInventory.lean   14

```lean
def reads := (slots M z).filter (fun i => decide (i ≠ 0))
```

**Mathematics**  List all nonzero slot reads.

**Reading Lean**  Filtering removes the distinguished zero and preserves repeated reads.

[D045](#D045)  [D073](#D073)  [D266](#D266)

<a id="D141"></a>
### D141   width

ShortRecords.lean   10

```lean
def width (a : Input) := a.1 + a.1
```

**Mathematics**  A name for an object needs twice the vertex width.

**Reading Lean**  It is the concatenation of two vertex names even when they agree.

[D046](#D046)  [F02](#F02)

## Dependency depth 2

<a id="D142"></a>
### D142   encRaw

Problem.lean   38–39

```lean
abbrev encRaw : (Graph × List ℕ) ↪ List Bool :=
  encProd encGraph (encList encNat)
```

**Mathematics**  Encode the graph and tour as a pair.

**Reading Lean**  The second component is the list encoding of natural numbers.

[F03](#F03)  [F20](#F20)

<a id="D143"></a>
### D143   Double.encTour

DoublePoly.lean   19

```lean
abbrev encTour := encList encNat
```

**Mathematics**  Use the standard encoding of a list of labels.

**Reading Lean**  It is the representation required by ListAnswer.



<a id="D144"></a>
### D144   TwoHubs.Shape

HubPromise.lean   11–14

```lean
def Shape (G : Graph) : Prop :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = G.induced.degree v ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3
```

**Mathematics**  Require an adjacent pair of equal degree with everyone else cubic.

**Reading Lean**  There is no strict lower bound on the selected degree in this predicate.

[F03](#F03)  [F11](#F11)  [F12](#F12)  [F14](#F14)

<a id="D145"></a>
### D145   LeftNet

ShortUniform.lean   42–43

```lean
abbrev LeftNet := Net.Uniform encKnown (fun z => leftSize z.val)
  (fun z => leftOut z.1.val z.2)
```

**Mathematics**  The left network computes leftOut at the prescribed raw input width.

**Reading Lean**  Uniform ties the encoded instance and record to a specific output function.

[D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D267](#D267)  [D268](#D268)  [D269](#D269)

<a id="D146"></a>
### D146   RightNet

ShortUniform.lean   44–45

```lean
abbrev RightNet := Net.Uniform encKnown (fun z => rightSize z.val)
  (fun z => rightOut z.1.val z.2)
```

**Mathematics**  The right network computes rightOut at its own input width.

**Reading Lean**  Changing the input width and output function gives the second lookup under the same uniformity contract.

[D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D267](#D267)  [D270](#D270)  [D271](#D271)

<a id="D147"></a>
### D147   Double.build

DoublePoly.lean   42

```lean
def build (x : Input) : Instance := x.M.output x.odd x.route
```

**Mathematics**  Build a promised SMITH instance from a marked input.

**Reading Lean**  The oddness and route proofs justify the output promises.

[D034](#D034)  [D102](#D102)  [D106](#D106)  [D272](#D272)  [D273](#D273)  [D274](#D274)  [D275](#D275)

<a id="D148"></a>
### D148   Undirected.recover

LeafSource.lean   78–79

```lean
def recover (x : Input × Name) : Name :=
  if known x.1 then x.2 else zeroVertex x.1.1
```

**Mathematics**  Return the recovered word if zero is a leaf, and zero otherwise.

**Reading Lean**  The branch depends on the original instance.

[D046](#D046)  [D082](#D082)  [D084](#D084)  [F02](#F02)  [F28](#F28)

<a id="D149"></a>
### D149   Geometry.decodeKnown

DirectMaps.lean   12–15

```lean
def decodeKnown (q : Known × List ℕ) : List Bool :=
  let F := family M
  let p := Double.Marked.recover (F.input q.1).p q.2
  unpack q.1.val ((realization M).compiler.read (q.1,(F.wires q.1).decode p))
```

**Mathematics**  Recover a changed side, decode its state and unpack the original vertex.

**Reading Lean**  The supplied marked path determines which side counts as changed.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D087](#D087)  [D097](#D097)  [D103](#D103)  [D104](#D104)  [D216](#D216)  [D218](#D218)  [D222](#D222)  [D273](#D273)  [D276](#D276)  [D277](#D277)  [D278](#D278)  [D279](#D279)

<a id="D150"></a>
### D150   Tape.T

ShortTape.lean   15

```lean
def T := stop M z + 2
```

**Mathematics**  Address T follows the last left gate by two places.

**Reading Lean**  The two added bits carry A and T even if the circuit already exposes those flags.

[D045](#D045)  [D073](#D073)  [D280](#D280)

<a id="D151"></a>
### D151   Tape.spanR

ShortTape.lean   18

```lean
def spanR := rightSize z.val + M.right.k z
```

**Mathematics**  The right span contains its record and its extension.

**Reading Lean**  k depends on the normalized input, so a single formula handles all circuit sizes.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D270](#D270)  [D271](#D271)  [D281](#D281)  [D282](#D282)

<a id="D152"></a>
### D152   Undirected.edgeInstance

LeafSource.lean   69–71

```lean
def edgeInstance : Known :=
  ⟨(1, ([], []), ([(.const true, [])], [1])), by rfl⟩
```

**Mathematics**  Use a single edge on one-bit vertices as the fallback instance.

**Reading Lean**  The closed term checks the known leaf by evaluation.

[D046](#D046)  [D073](#D073)  [D084](#D084)  [F02](#F02)

<a id="D153"></a>
### D153   SmithReduction.Code

RawStatement.lean   39–41

```lean
abbrev Code := List (Op × List ℕ) × List ℕ
```

**Mathematics**  Store circuit instructions and output indices.

**Reading Lean**  Each instruction contains an operation and its input indices.



<a id="D154"></a>
### D154   SmithReduction.unary

RawStatement.lean   52–54

```lean
def unary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun _ _ h => by simpa using congrArg List.length h⟩
```

**Mathematics**  Encode a natural by that many true bits.

**Reading Lean**  Length recovers the number, proving injectivity.



<a id="D155"></a>
### D155   SmithReduction.encodeCode

RawStatement.lean   68–70

```lean
def encodeCode : Code ↪ List Bool :=
  encProd (encList (encProd encodeOp (encList encNat))) (encList encNat)
```

**Mathematics**  Encode both instruction records and output indices.

**Reading Lean**  Nested products and lists preserve the circuit's structure.

[D153](#D153)  [D283](#D283)

<a id="D156"></a>
### D156   SmithReduction.degree

RawStatement.lean   128–130

```lean
noncomputable def degree (g : GraphData) (v : {x // x ∈ g.1}) : ℕ :=
  ((graph g).neighborSet v).ncard
```

**Mathematics**  Count distinct neighbors in the induced graph.

**Reading Lean**  The cardinality concerns a set, so duplicate records add nothing.

[D062](#D062)  [D157](#D157)

<a id="D157"></a>
### D157   SmithReduction.graph

RawStatement.lean   124–126

```lean
def graph (g : GraphData) : SimpleGraph {v // v ∈ g.1} :=
  (simple g).induce {v | v ∈ g.1}
```

**Mathematics**  Restrict adjacency to the listed vertices.

**Reading Lean**  Induce changes the vertex type to the indicated subtype.

[D062](#D062)  [D158](#D158)

<a id="D158"></a>
### D158   SmithReduction.simple

RawStatement.lean   120–122

```lean
def simple (g : GraphData) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ g.2
```

**Mathematics**  Turn the recorded pairs into a simple undirected graph.

**Reading Lean**  FromRel symmetrizes and drops loops.

[D062](#D062)

<a id="D159"></a>
### D159   SmithReduction.edges

RawStatement.lean   145–147

```lean
def edges (p : List ℕ) : Finset (Sym2 ℕ) :=
  ((p.zip (p.drop 1 ++ p.take 1)).map (fun e => s(e.1, e.2))).toFinset
```

**Mathematics**  Collect the cyclic unordered edges of a list.

**Reading Lean**  The shift includes the edge returning to the start.



<a id="D160"></a>
### D160   SmithReduction.isLeaf

RawStatement.lean   110–113

```lean
def isLeaf (a : Input) (u : List Bool) : Bool :=
  adjacent a u (left a u) !=
    (adjacent a u (right a u) && decide (right a u ≠ left a u))
```

**Mathematics**  Count parity among the distinct mutual proposals.

**Reading Lean**  The inequality is exclusive or. The extra test avoids counting the same proposal twice.

[D056](#D056)  [D284](#D284)  [D285](#D285)  [D286](#D286)

<a id="D161"></a>
### D161   Rotate.m

PathCode.lean   11

```lean
def m (x : Instance) := (G x).vertices.length
```

**Mathematics**  Count entries of the graph's vertex list.

**Reading Lean**  This size controls the available certificate space.

[D034](#D034)  [D137](#D137)  [F14](#F14)

<a id="D162"></a>
### D162   Rotate.step

PathLeaf.lean   17–18

```lean
def step (f : Instance → Port → Port) (z : Instance × List Bool) :=
  if guard z.1 z.2 then name z.1 (f z.1 (read z.1 z.2)) else z.2
```

**Mathematics**  Apply the neighbor operation to a valid name and leave all other strings fixed.

**Reading Lean**  Both functions use this wrapper, keeping malformed names isolated.

[D034](#D034)  [D069](#D069)  [D133](#D133)  [D135](#D135)  [D287](#D287)

<a id="D163"></a>
### D163   Rotate.flip

PathCode.lean   23

```lean
def flip (a : Port) : Port := (turn a.1 a.2,a.2)
```

**Mathematics**  Rotate a path and retain its pivot index.

**Reading Lean**  Repeating the same suffix reversal undoes the move.

[D133](#D133)  [D288](#D288)

<a id="D164"></a>
### D164   Rotate.origin

PathCode.lean   10

```lean
def origin (x : Instance) : Port := (Q x, center (pivots x (Q x)))
```

**Mathematics**  Pair the given tour with the middle pivot.

**Reading Lean**  Odd pivot count ensures a unique middle element on that tour.

[D034](#D034)  [D071](#D071)  [D133](#D133)  [D138](#D138)  [D289](#D289)

<a id="D165"></a>
### D165   Rotate.last

Rotation.lean   11

```lean
def last (p : List ℕ) := p.getD (p.length-1) 0
```

**Mathematics**  Return the last path label with a default of zero.

**Reading Lean**  The index uses truncated natural subtraction on empty input.



<a id="D166"></a>
### D166   PathTape

PathMain.lean   34–36

```lean
def PathTape (w : Name) :=
  ∃ v : Setting, v 0 = false ∧ Pairing.Net.bits v 0 (Tape.size M z) = w ∧
    ∃ j loop s, PathOK M z v j loop s
```

**Mathematics**  A successful word is the visible part of some successful setting.

**Reading Lean**  Existential witnesses for the hole and the omission data are hidden. Different settings outside the window count as the same word.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D076](#D076)  [D077](#D077)  [D082](#D082)  [D085](#D085)

<a id="D167"></a>
### D167   knownKey

ShortRecords.lean   174

```lean
def knownKey (z : Known) := key z.val (zeroVertex z.val.1)
```

**Mathematics**  The distinguished key represents the all-zero vertex.

**Reading Lean**  The input comes with a proof that this vertex is a leaf.

[D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D290](#D290)  [F02](#F02)  [F28](#F28)

<a id="D168"></a>
### D168   Slots.span

ShortLine.lean   12

```lean
def span := 4 + 26 * (table M z).length
```

**Mathematics**  The matching space uses 26 contacts per block and four framing labels.

**Reading Lean**  This counts matching labels. Path vertices and ring positions are counted separately.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D292](#D292)

<a id="D169"></a>
### D169   Slots.input

ShortGlobal.lean   52

```lean
def input := build M z (modes M z)
```

**Mathematics**  The initial program is the assembled matching in the initial modes.

**Reading Lean**  The data assignment is absent here. Only the program and its layout determine this side.

[D045](#D045)  [D073](#D073)  [D293](#D293)  [D294](#D294)

<a id="D170"></a>
### D170   Visits.free

PathTrace.lean   10–11

```lean
def free (A : List Action) (j : ℕ) :=
  ∀ k i, j = 2*k+2 → target A k = some i → i = 0
```

**Mathematics**  A free position cannot be a marker for a positive target.

**Reading Lean**  Implication matters. Unmarked positions qualify automatically. The separate path theorem excludes the spurious free positions.

[D295](#D295)  [D296](#D296)

<a id="D171"></a>
### D171   Visits.script

ShortSchedule.lean   21–23

```lean
def script :=
  front M z ++ writesV (F M z) ++ middle M z ++
    reverse (fire (cc M z) :: writesV (G M z))
```

**Mathematics**  The schedule starts the choices, writes forward, changes checks and unwinds the reverse computation.

**Reading Lean**  List concatenation fixes execution order. Reversal also inverts each action.

[D045](#D045)  [D073](#D073)  [D295](#D295)  [D297](#D297)  [D298](#D298)  [D299](#D299)  [D300](#D300)  [D301](#D301)  [D302](#D302)  [D303](#D303)  [D304](#D304)

<a id="D172"></a>
### D172   OddPath.Success

PathPhysical.lean   236–240

```lean
def Success (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ)
    (E : Wires V) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :=
  FitsPath m j s ∧ (loop = true → j = T m) ∧ Physical p a M m E j loop
```

**Mathematics**  Success requires feasible omissions, a restriction at the return end and connectivity.

**Reading Lean**  The loop flag can be true only at the last position. Physical enforces the connectivity condition independently.

[D078](#D078)  [D248](#D248)  [D305](#D305)  [D306](#D306)

<a id="D173"></a>
### D173   Pairing.pin

FiniteWord.lean   14

```lean
def pin (n : ℕ) [NeZero n] (u : ℕ) : Fin n := Fin.ofNat n u
```

**Mathematics**  Reduce a natural label to a finite pin.

**Reading Lean**  NeZero ensures the target finite type is inhabited. Correct address bounds prevent unintended wraparound.



<a id="D174"></a>
### D174   nonemptySpan

PathMain.lean   15

```lean
local instance nonemptySpan : NeZero (Slots.span M z)
```

**Mathematics**  The framing labels make the span nonzero.

**Reading Lean**  A local instance supplies the evidence needed by Fin.ofNat without passing it at each call.

[D045](#D045)  [D073](#D073)  [D168](#D168)

<a id="D175"></a>
### D175   Pairing.target

Command.lean   154

```lean
def target (cmds : Wiring) (i : ℕ) := (cmds[i]?.getD (0,0)).1
```

**Mathematics**  Read the first endpoint of command i.

**Reading Lean**  A default pair makes the operation total even past the end of the list.

[D079](#D079)  [D240](#D240)

<a id="D176"></a>
### D176   Pairing.pins

FiniteWord.lean   18

```lean
def pins (n : ℕ) [NeZero n] (W : Wiring) := rename (pin n) W
```

**Mathematics**  Convert every endpoint to a finite pin.

**Reading Lean**  The same renaming is applied to both ends of every wire.

[D173](#D173)  [D240](#D240)  [D248](#D248)  [D307](#D307)

<a id="D177"></a>
### D177   Pairing.stateAt

Command.lean   153

```lean
def stateAt (W : Wiring) (cmds : Wiring) (i : ℕ) := (cmds.take i).foldl step W
```

**Mathematics**  The matching after i commands is the fold over their prefix.

**Reading Lean**  At zero the initial matching remains unchanged. A step updates the current matching before the next step.

[D079](#D079)  [D240](#D240)  [D308](#D308)

<a id="D178"></a>
### D178   Slots.data

ShortLine.lean   24–25

```lean
def data (v : Setting) : Wiring :=
  [(1,2),(span M z - 1,0)] ++ ((table M z).map Prod.fst).flatMap (chunk M z v)
```

**Mathematics**  The passive exterior consists of two end connections and all data chunks.

**Reading Lean**  The list includes the closing wrap to zero. Each block receives its four read values from v.

[D045](#D045)  [D073](#D073)  [D076](#D076)  [D079](#D079)  [D168](#D168)  [D240](#D240)  [D292](#D292)  [D309](#D309)  [D310](#D310)

<a id="D179"></a>
### D179   Pairing.Schedule.compile

HubSchedule.lean   38

```lean
def compile (W : Wiring) (S : Script) := (S.foldl push (W,[])).2.reverse
```

**Mathematics**  Resolve all symbolic operations into commands.

**Reading Lean**  The accumulator contains a matching and a reversed output list. Only the second component is returned, restored to forward order.

[D079](#D079)  [D240](#D240)  [D311](#D311)  [D312](#D312)  [D313](#D313)

<a id="D180"></a>
### D180   Slots.framed

ShortAddresses.lean   149

```lean
def framed := (indexed M z).flatMap (fun j => emit j.1 j.2)
```

**Mathematics**  Expand each addressed action into a framed visit.

**Reading Lean**  flatMap concatenates whole words in temporal order.

[D045](#D045)  [D073](#D073)  [D295](#D295)  [D312](#D312)  [D314](#D314)  [D315](#D315)

<a id="D181"></a>
### D181   publicSource

ShortRecords.lean   52–53

```lean
def publicSource (a : Input) (s : Name) (x y : Bool) :=
  checkL a s = true ∧ before a (getL a s) x y = true
```

**Mathematics**  Before deletion require a valid left record and an offered choice.

**Reading Lean**  Comparisons to true lift Boolean tests into propositions.

[D046](#D046)  [D082](#D082)  [D316](#D316)  [D317](#D317)  [D318](#D318)

<a id="D182"></a>
### D182   publicTarget

ShortRecords.lean   55–56

```lean
def publicTarget (a : Input) (s : Name) (x y : Bool) :=
  checkL a s = true ∧ after a (getL a s) x y = true
```

**Mathematics**  After deletion require validity and an offer surviving the veto.

**Reading Lean**  The same record is used on both sides of change.

[D046](#D046)  [D082](#D082)  [D316](#D316)  [D318](#D318)  [D319](#D319)

<a id="D183"></a>
### D183   Undirected.oddAt

LeafSource.lean   30

```lean
abbrev oddAt := hasOddDegree fstN sndN
```

**Mathematics**  Compute degree parity from the two proposals.

**Reading Lean**  The imported predicate confirms reciprocity and avoids counting a repeated neighbor twice.

[D046](#D046)  [D320](#D320)  [D321](#D321)  [F23](#F23)

<a id="D184"></a>
### D184   Pairing.Net.window

Net.lean   17

```lean
def window (o k : ℕ) := List.range' (o+1) k
```

**Mathematics**  The window comprises o+1 through o+k.

**Reading Lean**  The second parameter of range' is a length.



<a id="D185"></a>
### D185   Tape.leftTape

ShortPublic.lean   18

```lean
def leftTape (s : Name) := (s ++ M.left.extend z s) ++ [flagA z.val s,flagT z.val s]
```

**Mathematics**  Form the left tape from a record, its unique gate extension and two flags.

**Reading Lean**  The list order agrees with the address arithmetic for A and T.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D082](#D082)  [D084](#D084)  [D268](#D268)  [D269](#D269)  [D322](#D322)  [D323](#D323)  [D324](#D324)  [D325](#D325)

<a id="D186"></a>
### D186   Tape.tailR

ShortOrder.lean   14

```lean
def tailR := 1 + width z.val + width z.val + width z.val + M.right.k z
```

**Mathematics**  The portion after x and y holds one indicator, three fields and right gates.

**Reading Lean**  The three fields have the doubled name width.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D141](#D141)  [D270](#D270)  [D271](#D271)  [D281](#D281)  [D282](#D282)

<a id="D187"></a>
### D187   Hub.Layout

Hub.lean   16–36

```lean
structure Layout where
  M : Double.Marked
  core : Finset ℕ
  ports : Finset ℕ
  mate : ℕ → ℕ
  attach : ℕ → ℕ
  start : M.v ∈ core
  hub_out : M.u ∉ core
  disjoint : ∀ a ∈ ports, a ∉ core
  declared : ∀ x ∈ core, x ∈ M.graph.vertices
  hub_neighbors : neighborhood M.graph M.u = insert M.v ports
  mate_mem : ∀ a ∈ ports, mate a ∈ ports
  mate_ne : ∀ a ∈ ports, mate a ≠ a
  mate_inv : ∀ a ∈ ports, mate (mate a) = a
  attach_mem : ∀ a ∈ ports, attach a ∈ core
  port_neighbors : ∀ a ∈ ports, neighborhood M.graph a = {M.u, mate a, attach a}
  core_degree : ∀ x ∈ core, (neighborhood M.graph x).card = 3
  vertices : ∀ x ∈ M.graph.vertices, x = M.u ∨ x ∈ ports ∨ x ∈ core
```

**Mathematics**  A layout gives the marked graph, core, ports and connections needed for state validity.

**Reading Lean**  Finite sets describe vertices. Maps specify the pairing and attachments.

[D107](#D107)  [D214](#D214)  [D223](#D223)  [D224](#D224)  [D326](#D326)  [F14](#F14)

<a id="D188"></a>
### D188   Hub.Layout.ports

Hub.lean   22

```lean
ports : Finset ℕ
```

**Mathematics**  Collect the available ports.

**Reading Lean**  Membership here is the first requirement on a valid state.

[D187](#D187)

<a id="D189"></a>
### D189   Hub.State.port

HubState.lean   17

```lean
port : ℕ
```

**Mathematics**  Read which port the state uses.

**Reading Lean**  This natural number refers to a graph label.

[D093](#D093)

<a id="D190"></a>
### D190   Hub.Layout.MatchingExcept

Hub.lean   173–178

```lean
structure MatchingExcept (L : Layout) (m : ℕ → ℕ → Prop) (z : ℕ) : Prop where
  internal : ∀ {x y}, m x y → x ∈ L.core ∧ y ∈ L.core ∧ L.M.graph.toSimpleGraph.Adj x y
  symm : ∀ {x y}, m x y → m y x
  uncovered : ∀ y, ¬m z y
  cover : ∀ x ∈ L.core, x ≠ z → ∃! y, m x y
```

**Mathematics**  Missing edges form a matching of the core leaving exactly z uncovered.

**Reading Lean**  Symmetry handles orientation. Unique existence gives every other vertex exactly one missing neighbor.

[D107](#D107)  [D187](#D187)  [D225](#D225)  [D327](#D327)  [F13](#F13)

<a id="D191"></a>
### D191   Hub.Layout.attach

Hub.lean   24

```lean
attach : ℕ → ℕ
```

**Mathematics**  Map each port to its attachment in the core.

**Reading Lean**  The selected attachment is the exceptional vertex of the missing matching.

[D187](#D187)

<a id="D192"></a>
### D192   Hub.Layout.CoreJoined

HubConverse.lean   189–190

```lean
def CoreJoined (L : Layout) (a : ℕ) (m : ℕ → ℕ → Prop) :=
  ∀ f : ℕ → Bool, L.CoreRespects a m f → ∀ x ∈ L.core, ∀ y ∈ L.core, f x = f y
```

**Mathematics**  Every Boolean coloring respecting the remaining connections is constant on the core.

**Reading Lean**  A disconnection would give a nonconstant coloring by component.

[D187](#D187)  [D327](#D327)  [D328](#D328)

<a id="D193"></a>
### D193   Hub.Wiring

HubGraph.lean   54–74

```lean
structure Wiring where
  G : Graph
  h : ℕ
  s : ℕ
  P : List ℕ
  mate : ℕ → ℕ
  attach : ℕ → ℕ
  start : s ∈ G.vertices
  fresh : h ∉ G.vertices
  outside : ∀ z ∈ P, z ∉ G.vertices
  hub_free : h ∉ P
  edges : ∀ x y, (x,y) ∈ G.edges → x ∈ G.vertices ∧ y ∈ G.vertices
  mate_mem : ∀ z ∈ P, mate z ∈ P
  mate_ne : ∀ z ∈ P, mate z ≠ z
  mate_inv : ∀ z ∈ P, mate (mate z) = z
  attach_mem : ∀ z ∈ P, attach z ∈ G.vertices
  cubic : ∀ x ∈ G.vertices, (neighborhood G x).card +
    (P.toFinset.filter fun z => attach z = x).card + (if x = s then 1 else 0) = 3
```

**Mathematics**  Store the core graph, hub, marked neighbor, ports and their wiring invariants.

**Reading Lean**  The structure bundles data and proofs needed to expand a simple graph.

[D326](#D326)  [F03](#F03)  [F09](#F09)  [F14](#F14)

<a id="D194"></a>
### D194   Hub.Wiring.marked

HubGraph.lean   203–210

```lean
def marked : Double.Marked where
  graph := W.expanded
  u := W.h
  v := W.s
  hu := by simp
  hv := by simp [W.start]
  hmark := (mem_neighborhood.mp (show W.s ∈ neighborhood W.expanded W.h by
    rw [W.hub_neighbors]; simp)).2
```

**Mathematics**  Mark the edge from the hub to the start vertex.

**Reading Lean**  The constructor checks that both endpoints and their edge exist.

[D193](#D193)  [D214](#D214)  [D329](#D329)  [D330](#D330)  [D331](#D331)  [F03](#F03)  [F13](#F13)  [F14](#F14)

<a id="D195"></a>
### D195   Hub.Wiring.G

HubGraph.lean   58

```lean
G : Graph
```

**Mathematics**  Extract the core before the hub and ports are added.

**Reading Lean**  The wiring proof later controls the expanded graph.

[D193](#D193)  [F03](#F03)

<a id="D196"></a>
### D196   Hub.Wiring.P

HubGraph.lean   61

```lean
P : List ℕ
```

**Mathematics**  Enumerate ports in the wiring.

**Reading Lean**  The list supports direct traversal and filtering.

[D193](#D193)

<a id="D197"></a>
### D197   Hub.Wiring.mate

HubGraph.lean   62

```lean
mate : ℕ → ℕ
```

**Mathematics**  Read a port's paired neighbor.

**Reading Lean**  The pairing links port vertices in the expanded graph.

[D193](#D193)

<a id="D198"></a>
### D198   Hub.Wiring.attach

HubGraph.lean   63

```lean
attach : ℕ → ℕ
```

**Mathematics**  Read where a port attaches.

**Reading Lean**  This function lands in the core on legal ports.

[D193](#D193)

<a id="D199"></a>
### D199   Hub.Wiring.hub_neighbors

HubGraph.lean   106–115

```lean
theorem hub_neighbors : neighborhood W.expanded W.h = insert W.s W.P.toFinset
```

**Mathematics**  Hub neighbors are precisely the start vertex and the port set.

**Reading Lean**  The finite-set equality supports counting distinct neighbors.

[D193](#D193)  [D196](#D196)  [D326](#D326)  [D329](#D329)  [D330](#D330)  [D331](#D331)

<a id="D200"></a>
### D200   Geometry.Frame.PairedEnds.wiring

Unspliced.lean   57

```lean
def wiring := expand A.projection.cover
```

**Mathematics**  Convert paired ends into concrete wiring.

**Reading Lean**  Expansion uses the certified cover after projection.

[D193](#D193)  [D231](#D231)  [D232](#D232)  [D247](#D247)  [D332](#D332)  [D333](#D333)  [D334](#D334)

<a id="D201"></a>
### D201   Geometry.coupled

FullPassive.lean   92–93

```lean
def coupled : (frame M z).PairedEnds :=
  ⟨skeleton M z,bridges M z,assembled M z,(initialized M z (supplied M z)).clean⟩
```

**Mathematics**  Couple the skeleton and bridges into paired ends.

**Reading Lean**  The construction provides a cover and proves cleanliness using the supplied state.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D115](#D115)  [D120](#D120)  [D127](#D127)  [D231](#D231)  [D232](#D232)  [D240](#D240)  [D249](#D249)  [D332](#D332)  [D335](#D335)  [D351](#D351)  [D494](#D494)

<a id="D202"></a>
### D202   Steps.Center

ShortSteps.lean   57–61

```lean
structure Center where
  target : ℕ
  guard : Guard
  main : Sel
  rev : Bool
```

**Mathematics**  A center bundles target, guard, selector and direction.

**Reading Lean**  This record describes a logical transition before translating it to a visit.

[D310](#D310)  [D336](#D336)

<a id="D203"></a>
### D203   Steps.run

ShortSteps.lean   171–175

```lean
def run :=
  cx M z :: cy M z :: cv M z ::
    (writes (away M z) (F M z) ++ undo (cc M z :: writes (back M z) (G M z)))
```

**Mathematics**  Enumerate candidate centers in the compiled walk.

**Reading Lean**  Concatenation records forward steps and the reversed steps that undo work.

[D045](#D045)  [D073](#D073)  [D202](#D202)  [D299](#D299)  [D303](#D303)  [D304](#D304)  [D337](#D337)  [D338](#D338)  [D339](#D339)  [D340](#D340)  [D341](#D341)  [D342](#D342)  [D343](#D343)

<a id="D204"></a>
### D204   Steps.Center.target

ShortSteps.lean   58

```lean
target : ℕ
```

**Mathematics**  Project the address assigned to the center.

**Reading Lean**  Zero indicates the public test. Positive targets are private.

[D202](#D202)

<a id="D205"></a>
### D205   Steps.passes

ShortSteps.lean   67–68

```lean
def passes (v : Setting) (c : Center) :=
  ready v c.guard ∧ seen v c.main Fast.thirdRow
```

**Mathematics**  A center passes when its guard is ready and its main block produces the designated observation.

**Reading Lean**  The conjunction distinguishes surrounding conditions from the local read.

[D076](#D076)  [D202](#D202)  [D344](#D344)  [D345](#D345)  [D346](#D346)  [D347](#D347)  [D348](#D348)

<a id="D206"></a>
### D206   Geometry.flags

PhaseIO.lean   30–31

```lean
def flags (w : Name) (i : ℕ) : Bool :=
  if i = 0 then true else !(w.getD ((markers M z).idxOf i) false)
```

**Mathematics**  Set flag zero to true and negate the word bit indexed by each marker.

**Reading Lean**  The index lookup converts a physical label back into cell order.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D125](#D125)

<a id="D207"></a>
### D207   Layout

ShortAdapter.lean   10–20

```lean
structure Layout (M : Networks) where
  wires : Known → Wiring
  place : Known × Name → Code
  phases : Known × Code → Name
  classify : ∀ z d, (state d).Valid (wires z).layout ↔
    ∃ w, Accepted M z w ∧ state d = state (place (z,w))
  inverse : ∀ z d w, Accepted M z w →
    state d = state (place (z,w)) → phases (z,d) = w
```

**Mathematics**  A layout relates normalized inputs, codes and visible words.

**Reading Lean**  Its fields describe the maps and the evidence needed to classify states.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D092](#D092)  [D093](#D093)  [D193](#D193)

<a id="D208"></a>
### D208   Geometry.layout

Interface.lean   153–158

```lean
def layout : Short.Layout M where
  wires z := (P z).paired.wiring
  place := place M
  phases := phases M
  classify z := (P z).classify
  inverse z _ _ hw := phases_inverse M z (accepted_len M z hw)
```

**Mathematics**  Build that layout from a family of diagrams.

**Reading Lean**  Each diagram supplies wiring and classification at one input.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D092](#D092)  [D093](#D093)  [D094](#D094)  [D115](#D115)  [D193](#D193)  [D200](#D200)  [D207](#D207)  [D209](#D209)  [D349](#D349)  [D350](#D350)

<a id="D209"></a>
### D209   Geometry.Diagram

Interface.lean   90–101

```lean
structure Diagram where
  W : Pairing.Wiring
  D : Pairing.Wiring
  cover : Pairing.Layout (frame M z).ends W D
  passive : ∀ a v b, (frame M z).Hole a v → v.Valid (board M z) →
    v.ring = 0 → b 0 = true →
    ((frame M z).Test (W++D) a (state ((frame M z).write a v b)).missing ↔ runPath M z a v b)
  active : ∀ (A : (frame M z).PairedEnds) a v d, Frame.Matching A a d →
    (frame M z).Hole a v → v.ring ≠ 0 →
    ∃ e t x, Lift (frame M z) (W++D) a (state d).missing
      (chain M z v.ring).ring ((chain M z v.ring).exterior e t x) (activeW M z v d)
```

**Mathematics**  A diagram certifies both possible locations of the hole.

**Reading Lean**  Passive handles ring zero through a path test. Active supplies a lift for a child ring, which lets a local obstruction rule it out.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D087](#D087)  [D091](#D091)  [D113](#D113)  [D114](#D114)  [D115](#D115)  [D116](#D116)  [D117](#D117)  [D118](#D118)  [D119](#D119)  [D121](#D121)  [D122](#D122)  [D232](#D232)  [D240](#D240)  [D255](#D255)  [D256](#D256)  [D332](#D332)  [D351](#D351)  [D352](#D352)  [D353](#D353)  [D354](#D354)  [D355](#D355)  [D356](#D356)

<a id="D210"></a>
### D210   Geometry.leafTapes

Interface.lean   170–175

```lean
def leafTapes (M : Networks) (z : Known) :
    {u // goodLeaf z.val u} ≃ {w // PathTape M z w} where
  toFun u := ⟨_,(path_tape_iff M z _).mpr ((Transport.good_iff M z _).mpr ⟨u,u.property,rfl⟩)⟩
  invFun w := ⟨_,((Transport.canonical M z _).mp w.property).1⟩
  left_inv u := Subtype.ext (Transport.recover M z u.property)
  right_inv w := Subtype.ext ((Transport.canonical M z _).mp w.property).2
```

**Mathematics**  Identify true leaves with accepted tape words.

**Reading Lean**  The two implications along the path and transport correspondences build the forward witness.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D095](#D095)  [D166](#D166)  [D357](#D357)  [D358](#D358)

<a id="D211"></a>
### D211   Layout.bijection

MarkedTapes.lean   54–63

```lean
noncomputable def bijection :
    {w // PathTape M z w} ≃ P.markedEdges z where
  toFun w := ⟨tourEdges (P.tour z w.1),_,(P.tour_spec z w.2).1,rfl⟩
  invFun e := ⟨P.readTour z e.2.choose,(P.tour_classify z e.2.choose_spec.1).1⟩
  left_inv w := by
    apply Subtype.ext
    let e : P.markedEdges z := ⟨tourEdges (P.tour z w.1),_,(P.tour_spec z w.2).1,rfl⟩
    exact ((P.same_tape z e.2.choose_spec.1 (P.tour_spec z w.2).1).mpr
      e.2.choose_spec.2).trans (P.read_tour z w.2)
  right_inv e := Subtype.ext ((P.tour_read z e.2.choose_spec.1).symm.trans e.2.choose_spec.2)
```

**Mathematics**  Identify accepted words with marked cycle edge sets.

**Reading Lean**  The forward map traverses the selected graph. The inverse reads phases from a representative tour.

[D045](#D045)  [D055](#D055)  [D073](#D073)  [D082](#D082)  [D089](#D089)  [D096](#D096)  [D109](#D109)  [D110](#D110)  [D166](#D166)  [D207](#D207)  [D359](#D359)  [D360](#D360)

<a id="D212"></a>
### D212   Geometry.assemble

ActiveTest.lean   110–119

```lean
def assemble (h : Links M z D) (ho : Openings M z D) : Diagram M z where
  W := skeleton M z
  D := D
  cover := cover M z h.ports
  passive _ _ _ hv hd hr hb := passive_test h hv hd hr hb
  active := by
    intro A a v d hm hv hr
    have hi := ((board M z).mem_rings.mp hv.free.1).resolve_left hr
    obtain ⟨e,t,x,hex⟩ := ho v.ring hi (fun i => ((board M z).read d).bit i 0)
    exact ⟨e,t,x,active_lift hm hv hr hex⟩
```

**Mathematics**  Assemble a diagram from bridge links and local openings.

**Reading Lean**  The record assigns the passive and active arguments to their respective fields.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D087](#D087)  [D091](#D091)  [D113](#D113)  [D114](#D114)  [D115](#D115)  [D116](#D116)  [D117](#D117)  [D118](#D118)  [D119](#D119)  [D121](#D121)  [D122](#D122)  [D126](#D126)  [D209](#D209)  [D232](#D232)  [D240](#D240)  [D249](#D249)  [D255](#D255)  [D256](#D256)  [D332](#D332)  [D351](#D351)  [D352](#D352)  [D353](#D353)  [D354](#D354)  [D355](#D355)  [D356](#D356)  [D361](#D361)  [D362](#D362)

<a id="D213"></a>
### D213   Geometry.links

FullPassive.lean   71–72

```lean
theorem links : Links M z (bridges M z)
```

**Mathematics**  The chosen bridges satisfy the required link conditions.

**Reading Lean**  This theorem discharges the wiring hypothesis for assembly.

[D045](#D045)  [D073](#D073)  [D127](#D127)  [D361](#D361)

<a id="D214"></a>
### D214   Double.Marked

DoubleGraph.lean   48–55

```lean
structure Marked where
  graph : Graph
  u : ℕ
  v : ℕ
  hu : u ∈ graph.vertices
  hv : v ∈ graph.vertices
  hmark : graph.toSimpleGraph.Adj u v
```

**Mathematics**  Mark one actual edge of a graph by its two endpoints.

**Reading Lean**  The proofs constrain the endpoints and certify adjacency.

[F03](#F03)  [F13](#F13)  [F14](#F14)

<a id="D215"></a>
### D215   Double.Marked.Route

DoubleTour.lean   55–60

```lean
structure Route (p : List ℕ) : Prop where
  original : IsTour M.graph p
  begins : p.head? = some M.u
  ends : p.getLast? = some M.v
  internal : p.IsChain (fun x y => M.graph.toSimpleGraph.Adj x y ∧ s(x,y) ≠ M.mark)
```

**Mathematics**  A route lists a Hamiltonian tour from u to v with the mark used at closure.

**Reading Lean**  The internal chain explicitly excludes the mark on all ordinary steps.

[D052](#D052)  [D107](#D107)  [D108](#D108)  [D214](#D214)  [D223](#D223)  [D224](#D224)  [F13](#F13)

<a id="D216"></a>
### D216   Hub.Family

HubReduction.lean   21–25

```lean
structure Family (α : Type) where
  wires : α → Wiring
  initial : α → Code
  valid : ∀ x, (state (initial x)).Valid (wires x).layout
```

**Mathematics**  Supply a wiring and a valid initial code for every parameter.

**Reading Lean**  The last field refers to the first two, tying the witness to this wiring.

[D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D193](#D193)

<a id="D217"></a>
### D217   Hub.Wiring.input

HubState.lean   176–177

```lean
def input (d : Code) (hd : (state d).Valid W.layout) : Double.Input :=
  ⟨W.marked,W.order d,W.odd,(W.order_spec hd).1⟩
```

**Mathematics**  Turn a valid code into a marked graph with a known route.

**Reading Lean**  The order algorithm supplies the list. Its correctness proof certifies the route.

[D051](#D051)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D102](#D102)  [D107](#D107)  [D193](#D193)  [D194](#D194)  [D214](#D214)  [D215](#D215)  [D363](#D363)  [D364](#D364)

<a id="D218"></a>
### D218   Hub.Family.wires

HubReduction.lean   23

```lean
wires : α → Wiring
```

**Mathematics**  Choose wiring at a parameter value.

**Reading Lean**  The domain is abstract so several constructions can use the same interface.

[D193](#D193)  [D216](#D216)

<a id="D219"></a>
### D219   Hub.Family.initial

HubReduction.lean   24

```lean
initial : α → Code
```

**Mathematics**  Choose the supplied code at each input.

**Reading Lean**  Validity is a separate field.

[D087](#D087)  [D216](#D216)

<a id="D220"></a>
### D220   Hub.Family.valid

HubReduction.lean   25

```lean
valid : ∀ x, (state (initial x)).Valid (wires x).layout
```

**Mathematics**  Certify that each supplied code gives a valid state.

**Reading Lean**  The state and layout come from the same parameter.

[D088](#D088)  [D089](#D089)  [D091](#D091)  [D216](#D216)  [D218](#D218)  [D219](#D219)

<a id="D221"></a>
### D221   Realization.family

ShortReduction.lean   61–64

```lean
def family : Family Known where
  wires := C.wires
  initial z := C.emit z (knownKey z)
  valid z := (C.exactStates _ _).mpr ⟨_,startChange z,rfl⟩
```

**Mathematics**  Generate the initial code from the known key.

**Reading Lean**  Exact classification proves its validity from the starting witness.

[D073](#D073)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D167](#D167)  [D193](#D193)  [D216](#D216)  [D365](#D365)  [D366](#D366)  [D367](#D367)

<a id="D222"></a>
### D222   Layout.compiler

ShortAdapter.lean   30–46

```lean
def compiler : Realization where
  wires := P.wires
  emit z s := P.place (z,publicTape M z s)
  read q := (P.phases q).take (leftSize q.1.val)
  exactStates := by
    intro z d
    rw [P.classify]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨s,hs,rfl⟩ := (accepted_iff M z w).mp hw
      exact ⟨s,hs,he⟩
    · rintro ⟨s,hs,he⟩
      exact ⟨_,(accepted_iff M z _).mpr ⟨s,hs,rfl⟩,he⟩
  inverse := by
    intro z d s hs he
    rw [P.inverse z d _ ((accepted_iff M z _).mpr ⟨s,hs,rfl⟩) he]
    exact public_inverse M z s hs
```

**Mathematics**  Turn a tape layout into an encoder and reader of source keys.

**Reading Lean**  The reader takes the relevant prefix of the recovered phases.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D082](#D082)  [D083](#D083)  [D084](#D084)  [D086](#D086)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D093](#D093)  [D110](#D110)  [D193](#D193)  [D207](#D207)  [D268](#D268)  [D365](#D365)  [D368](#D368)  [D369](#D369)

<a id="D223"></a>
### D223   Double.Marked.u

DoubleGraph.lean   51

```lean
u : ℕ
```

**Mathematics**  Select the start endpoint of the mark.

**Reading Lean**  Route uses it as the head of the list.

[D214](#D214)

<a id="D224"></a>
### D224   Double.Marked.v

DoubleGraph.lean   52

```lean
v : ℕ
```

**Mathematics**  Select the end endpoint of the mark.

**Reading Lean**  Route uses it as the last label.

[D214](#D214)

<a id="D225"></a>
### D225   Hub.Layout.M

Hub.lean   20

```lean
M : Double.Marked
```

**Mathematics**  Read the marked graph underlying the layout.

**Reading Lean**  This is the graph in the marked-tour predicate.

[D187](#D187)  [D214](#D214)

<a id="D226"></a>
### D226   Hub.Uses

HubTour.lean   13

```lean
def Uses (p : List ℕ) (x y : ℕ) := s(x,y) ∈ tourEdges p
```

**Mathematics**  Test whether a tour uses a given edge.

**Reading Lean**  Unordered membership treats both directions alike.

[D055](#D055)

<a id="D227"></a>
### D227   Double.tag

DoubleGraph.lean   18

```lean
def tag (i : Bool) (a : ℕ) := 2 * a + i.toNat
```

**Mathematics**  Encode a side and a vertex as one label.

**Reading Lean**  Parity records the side, while division by two recovers the label.



<a id="D228"></a>
### D228   Double.Marked.inside

DoubleGraph.lean   67–68

```lean
def inside (i : Bool) :=
  (M.graph.edges.filter M.unmarked).map (Prod.map (tag i) (tag i))
```

**Mathematics**  Retain and retag the edges other than the mark on one side.

**Reading Lean**  Filtering precedes relabeling both endpoints.

[D107](#D107)  [D214](#D214)  [D227](#D227)  [D370](#D370)  [F09](#F09)

<a id="D229"></a>
### D229   Double.Input.split

PairedTours.lean   79

```lean
noncomputable def split (E : cycles X.M.doubled) := (X.sideCycle false E, X.sideCycle true E)
```

**Mathematics**  Split a doubled cycle into its two side cycles.

**Reading Lean**  The Boolean order fixes which member of the pair comes first.

[D100](#D100)  [D102](#D102)  [D105](#D105)  [D106](#D106)  [D111](#D111)  [D371](#D371)

<a id="D230"></a>
### D230   Double.Input.split_bijective

PairedTours.lean   81–110

```lean
theorem split_bijective : Function.Bijective X.split
```

**Mathematics**  Splitting is a bijection.

**Reading Lean**  Injectivity gives uniqueness and surjectivity ensures every ordered pair occurs.

[D100](#D100)  [D102](#D102)  [D105](#D105)  [D106](#D106)  [D111](#D111)  [D229](#D229)

<a id="D231"></a>
### D231   Geometry.Frame

OpenCore.lean   9–12

```lean
structure Frame where
  S : Shape
  clear : S.size 0 - 1 ∉ S.children
  room : ∀ i ∈ S.children, 34 ≤ S.size i
```

**Mathematics**  A frame specifies the ring shape with room for the required openings.

**Reading Lean**  The parent end is clear and each child has at least 34 positions.

[D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D232"></a>
### D232   Geometry.Frame.ends

PortSet.lean   10

```lean
def ends := 1 :: F.first :: F.B.free.filter (fun x => !(F.tipList.contains x))
```

**Mathematics**  Enumerate ends available for wiring.

**Reading Lean**  The specially treated labels precede the free positions with chord tips removed.

[D231](#D231)  [D234](#D234)  [D375](#D375)  [D376](#D376)  [D377](#D377)

<a id="D233"></a>
### D233   Hub.Move.Free

HubPhases.lean   18–20

```lean
def Free (d : Move) (B : Board) : Prop :=
  d.ring ∈ B.rings ∧ d.slot < B.size d.ring ∧
    (d.slot = 0 → d.ring = 0) ∧ (d.ring = 0 → d.slot ∉ B.children)
```

**Mathematics**  A move must lie in range and avoid reserved attachments.

**Reading Lean**  Slot zero is confined to the parent. Child labels occupy special slots there.

[D113](#D113)  [D118](#D118)  [D238](#D238)  [D239](#D239)  [D378](#D378)  [D379](#D379)  [D380](#D380)

<a id="D234"></a>
### D234   Geometry.Frame.B

OpenCore.lean   30

```lean
abbrev B := F.S.board
```

**Mathematics**  Take the board determined by the frame shape.

**Reading Lean**  The projection adds the shape's canonical numbering.

[D231](#D231)  [D238](#D238)  [D381](#D381)  [D382](#D382)

<a id="D235"></a>
### D235   Hub.Move.label

HubPhases.lean   25–26

```lean
def label (d : Move) (B : Board) :=
  if d.slot = 0 then 0 else B.pos d.ring d.slot
```

**Mathematics**  Translate a move into a vertex label.

**Reading Lean**  Slot zero has the special label zero.

[D113](#D113)  [D118](#D118)  [D238](#D238)  [D239](#D239)  [D252](#D252)

<a id="D236"></a>
### D236   Geometry.Frame.atCore

PortSet.lean   11

```lean
def atCore (x : ℕ) := if x = 1 then F.last else x
```

**Mathematics**  Attach end one at the final vertex and every other end at its own label.

**Reading Lean**  This exceptional case accommodates the opened parent ring.

[D231](#D231)  [D383](#D383)

<a id="D237"></a>
### D237   Geometry.shape

Dimensions.lean   55–69

```lean
def shape : Shape where
  children := markers M z
  size := extent M z
  odd a ha := by
    obtain ⟨i,_,rfl⟩ := (marker_iff M z _).mp ha
    unfold mark; omega
  bound a ha := by
    obtain ⟨i,hi,rfl⟩ := (marker_iff M z _).mp ha
    change mark M z i < R M z
    exact Nat.lt_of_succ_lt (mark_bound M z hi).2
  long a _ := by
    have := long M z
    unfold extent n; split <;> omega
  even a _ := by unfold extent R n; split <;> omega
  nodup := markers_nd M z
```

**Mathematics**  Construct a shape with one child per marker.

**Reading Lean**  The remaining fields certify the required arithmetic and disjointness.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D372](#D372)  [D384](#D384)  [D385](#D385)

<a id="D238"></a>
### D238   Hub.Board

HubBoard.lean   15–24

```lean
structure Board where
  children : List ℕ
  size : ℕ → ℕ
  loc : ℕ → ℕ → ℕ
  odd : ∀ j ∈ children, j % 2 = 1
  bound : ∀ j ∈ children, j < size 0
  long : ∀ i ∈ 0 :: children, 6 ≤ size i
  even : ∀ i ∈ 0 :: children, size i % 2 = 0
  inj : ∀ i ∈ 0 :: children, ∀ k < size i, ∀ j ∈ 0 :: children, ∀ l < size j,
    loc i k = loc j l → i = j ∧ k = l
```

**Mathematics**  A board lays out rings and assigns positions to coordinates.

**Reading Lean**  The structure stores lengths, numbering and their consistency conditions.



<a id="D239"></a>
### D239   Hub.Move.slot

HubPhases.lean   14

```lean
slot : ℕ
```

**Mathematics**  Read the position within the chosen ring.

**Reading Lean**  Together with the ring index this locates the move.

[D113](#D113)

<a id="D240"></a>
### D240   Pairing.Wiring

Pairing.lean   12

```lean
abbrev Wiring := List Wire
```

**Mathematics**  Concrete wiring is a list of pairs of labels.

**Reading Lean**  Matching conditions are proved separately. List representation retains repeated connections.

[D079](#D079)

<a id="D241"></a>
### D241   Network.Color

Connectivity.lean   18

```lean
abbrev Color (V : Type) := V → Bool
```

**Mathematics**  A two-coloring assigns a Boolean to each site.

**Reading Lean**  The site type is generic. This provides a connectivity test without graph traversal.



<a id="D242"></a>
### D242   Geometry.Frame.kept

HubExpansion.lean   72–74

```lean
def kept (m : ℕ → ℕ → Prop) (g : Color ℕ) :=
  ∀ x ∈ F.core.vertices, ∀ y ∈ F.core.vertices, F.core.toSimpleGraph.Adj x y →
    ¬m x y → g x = g y
```

**Mathematics**  A permissible coloring agrees along every retained core edge.

**Reading Lean**  The implication excludes edges in the missing matching.

[D231](#D231)  [D241](#D241)  [D246](#D246)  [F13](#F13)  [F14](#F14)

<a id="D243"></a>
### D243   Network.Respects

Connectivity.lean   21

```lean
def Respects (E : Wires V) (f : Color V) := ∀ e ∈ E, f e.1 = f e.2
```

**Mathematics**  An admissible coloring agrees across each wire.

**Reading Lean**  The universal quantifier checks both endpoints of every occurrence.

[D241](#D241)  [D248](#D248)

<a id="D244"></a>
### D244   Geometry.Frame.redirect

HubExpansion.lean   70

```lean
def redirect (a x : ℕ) := if x = a then 0 else F.atCore x
```

**Mathematics**  Redirect the chosen end to zero.

**Reading Lean**  Other ends keep their usual core attachments.

[D231](#D231)  [D236](#D236)

<a id="D245"></a>
### D245   Pairing.Within

Splice.lean   21

```lean
def Within (S : List ℕ) (f : Color ℕ) (c : Bool) := ∀ i ∈ S, f i = c
```

**Mathematics**  All labels in a list have color c.

**Reading Lean**  The universal statement is vacuous for an empty list.

[D241](#D241)

<a id="D246"></a>
### D246   Geometry.Frame.core

OpenCore.lean   36–37

```lean
def core : Graph :=
  ⟨F.B.core.vertices,F.B.core.edges.filter (fun e => decide (e ≠ (F.last,F.first))) ++ F.chords⟩
```

**Mathematics**  Open the parent ring and insert the child chords.

**Reading Lean**  The vertex list stays fixed while the closing edge is filtered out.

[D231](#D231)  [D234](#D234)  [D375](#D375)  [D383](#D383)  [D386](#D386)  [D387](#D387)  [F03](#F03)  [F09](#F09)  [F14](#F14)

<a id="D247"></a>
### D247   Network.ends

Connectivity.lean   66–67

```lean
def ends (E : Wires V) : List V := E.flatMap fun e => [e.1,e.2]
```

**Mathematics**  List both ends of every wire.

**Reading Lean**  FlatMap retains multiplicity for disjointness checks.

[D248](#D248)

<a id="D248"></a>
### D248   Network.Wires

Connectivity.lean   17

```lean
abbrev Wires (V : Type) := List (V × V)
```

**Mathematics**  Abstract wires are pairs of sites, stored with multiplicities.

**Reading Lean**  The polymorphic site type supports both finite pins and the larger space containing path legs.



<a id="D249"></a>
### D249   Geometry.skeleton

WireNames.lean   48

```lean
def skeleton := loom M z ++ (markers M z).flatMap (piece M z)
```

**Mathematics**  Join the parent loom to all child pieces.

**Reading Lean**  Mapping over markers creates the local copies.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D388](#D388)  [D389](#D389)

<a id="D250"></a>
### D250   Geometry.Frame.port

HubExpansion.lean   10

```lean
def port (a : ℕ) := 2*a+3
```

**Mathematics**  Assign an odd port label to each end.

**Reading Lean**  The offset separates these labels from the hub.

[D231](#D231)

<a id="D251"></a>
### D251   Hub.Move.write

HubAcceptance.lean   29–30

```lean
def write (d : Move) (B : Board) (b : ℕ → Bool) : Code :=
  B.write (d.label B) (d.marks b)
```

**Mathematics**  Write the missing edges corresponding to a move and flags.

**Reading Lean**  The board receives the chosen label and ring marks.

[D087](#D087)  [D113](#D113)  [D235](#D235)  [D238](#D238)  [D390](#D390)  [D391](#D391)

<a id="D252"></a>
### D252   Hub.Board.pos

HubBoard.lean   32

```lean
def pos (i k : ℕ) := 2 * (B.loc i k + 1)
```

**Mathematics**  Assign a positive even label to a board coordinate.

**Reading Lean**  The successor leaves zero available for the special vertex.

[D238](#D238)  [D392](#D392)

<a id="D253"></a>
### D253   Geometry.mark

MarkerIndex.lean   59

```lean
def mark (i : ℕ) := 2 * index M z i + 1
```

**Mathematics**  Assign an odd marker to a cell position.

**Reading Lean**  Doubling and adding one makes the reserved parity explicit.

[D045](#D045)  [D073](#D073)  [D393](#D393)

<a id="D254"></a>
### D254   Geometry.Exposure

ActiveTest.lean   8–17

```lean
def Exposure (D : Pairing.Wiring) (b : ℕ → Bool) (i : ℕ) (E : Window) :=
  ∀ w : Color ℕ, E.allows w →
    ∃ (f g : Color ℕ) (p : Palette),
    program M z f g ∧ Punctured (L M z) i g ∧ Bridges M z D f g p ∧
    (∀ j ∈ markers M z, j ≠ i → Respects (signals M z j (b j)) (feed (g j) (p j))) ∧
    f 0 = w (E.port 0) ∧
    (∀ k ∈ positive (chain M z i).ring.r, p i k = w (E.port k)) ∧
    ((∀ k < Slots.span M z, f k = f 0) → (∀ k ≤ 2*L M z, g k = f 0) →
      (∀ j ∈ markers M z, ∀ k ∈ positive (chain M z j).ring.r, p j k = f 0) →
      ∀ k < E.width, w k = f 0)
```

**Mathematics**  Local colorings of the exposed window extend to the surrounding program and remaining rings.

**Reading Lean**  The final implication reflects constancy back to the window. A nonconstant local witness therefore gives a global obstruction.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D139](#D139)  [D168](#D168)  [D240](#D240)  [D241](#D241)  [D243](#D243)  [D256](#D256)  [D355](#D355)  [D394](#D394)  [D395](#D395)  [D396](#D396)  [D397](#D397)  [D398](#D398)  [D399](#D399)  [D400](#D400)  [D401](#D401)  [D402](#D402)  [D403](#D403)  [D404](#D404)  [D405](#D405)

<a id="D255"></a>
### D255   Hub.SmallChain.exterior

EightChain.lean   96

```lean
exterior : Bool → Bool → Bool → Window
```

**Mathematics**  Select the exterior window from three Boolean parameters.

**Reading Lean**  This field packages the finitely many local environments.

[D394](#D394)  [D406](#D406)

<a id="D256"></a>
### D256   Geometry.chain

Interface.lean   60

```lean
def chain (i : ℕ) := CompactChain.build (extra M z (child M z i))
```

**Mathematics**  Choose the child chain for a marker.

**Reading Lean**  The number of extra reads determines its length.

[D045](#D045)  [D073](#D073)  [D406](#D406)  [D407](#D407)  [D408](#D408)  [D409](#D409)

<a id="D257"></a>
### D257   Geometry.ground

Patch.lean   44

```lean
def ground := rename (dataSide M z) (spacers M z ++ (channel M z 0).flatMap fixedData)
```

**Mathematics**  Wire the spacers and fixed data on channel zero.

**Reading Lean**  Rename moves this local description to physical labels.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D248](#D248)  [D307](#D307)  [D410](#D410)  [D411](#D411)  [D412](#D412)  [D413](#D413)  [D414](#D414)

<a id="D258"></a>
### D258   Geometry.harness

Patch.lean   51

```lean
def harness (i : ℕ) := lead M z i :: (ties M z i ++ extensions M z i)
```

**Mathematics**  Join the lead, ties and extensions of one cell.

**Reading Lean**  Cons adds one wire before the other lists.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D240](#D240)  [D415](#D415)  [D416](#D416)  [D417](#D417)

<a id="D259"></a>
### D259   Geometry.ids

ReadInventory.lean   15

```lean
def ids := window 0 (Tape.size M z)
```

**Mathematics**  List tape cell indices in order.

**Reading Lean**  A window of the tape length starts at zero.

[D045](#D045)  [D049](#D049)  [D073](#D073)  [D184](#D184)

<a id="D260"></a>
### D260   Plain.D

PlainTour.lean   10

```lean
def D : Decoder Double.encTour := .list .nat
```

**Mathematics**  Use the decoder for a list of natural numbers.

**Reading Lean**  The two constructors specify container and element type.

[D143](#D143)  [F30](#F30)  [F32](#F32)  [F33](#F33)

<a id="D261"></a>
### D261   Plain.test

PlainTour.lean   12–14

```lean
def test (x : Instance) (p : List ℕ) :=
  Graph.enumeratesBool x.val.1.vertices p && decide (3 ≤ p.length) &&
  Graph.cycleChainBool x.val.1.adjBool p && !decide (tourEdges p = tourEdges x.val.2)
```

**Mathematics**  Check a proposed replacement tour by Boolean tests.

**Reading Lean**  The checks cover enumeration, length, adjacency and edge difference.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D055](#D055)  [F03](#F03)  [F04](#F04)  [F06](#F06)  [F10](#F10)  [F14](#F14)

<a id="D262"></a>
### D262   Geometry.R

Dimensions.lean   15

```lean
def R := 2 * L M z + 2
```

**Mathematics**  Reserve two parent positions per command plus two.

**Reading Lean**  This gives the size of ring zero.

[D045](#D045)  [D073](#D073)  [D139](#D139)

<a id="D263"></a>
### D263   Geometry.n

ReadInventory.lean   18

```lean
def n (i : ℕ) := 34 + 8 * extra M z i
```

**Mathematics**  Give each child 34 positions plus eight per extra read.

**Reading Lean**  The argument identifies a tape cell.

[D045](#D045)  [D073](#D073)  [D408](#D408)

<a id="D264"></a>
### D264   Rotate.raw

PathCode.lean   13–15

```lean
def raw (x : Instance) (a : Port) : List Bool :=
  true :: (certificate (G x).vertices a.1 ++
    padBits (m x) (List.replicate a.2 true))
```

**Mathematics**  Encode a non-special port by a tag, a path certificate and a padded unary pivot.

**Reading Lean**  The leading true bit separates every such name from zero.

[D034](#D034)  [D133](#D133)  [D137](#D137)  [D161](#D161)  [D418](#D418)  [F14](#F14)  [F25](#F25)

<a id="D265"></a>
### D265   Rotate.mate

PivotCount.lean   77

```lean
def mate (l : List ℕ) (i : ℕ) := l.getD (l.length-1-l.idxOf i) 0
```

**Mathematics**  Return the element in the reflected list position.

**Reading Lean**  If the rank is j, its partner has rank length minus one minus j.



<a id="D266"></a>
### D266   Geometry.slots

ReadInventory.lean   13

```lean
def slots := ((blocks M z).flatMap inputs).map Prod.fst
```

**Mathematics**  Collect the first coordinates of block inputs.

**Reading Lean**  Repeated entries retain the multiplicity of reads.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D419](#D419)  [D420](#D420)  [D421](#D421)

## Dependency depth 3

<a id="D267"></a>
### D267   Pairing.Net.Uniform

Net.lean   42–50

```lean
structure Uniform {α : Type} (enc : α ↪ List Bool) (n : α → ℕ)
    (F : α × List Bool → List Bool) where
  k : α → ℕ
  D : α → ℕ → Data
  extend : α → List Bool → List Bool
  costK : ComputableInPolyTime k enc encUnary
  costD : ComputableInPolyTime (fun p : α × ℕ => D p.1 p.2) (encProd enc encNat) encData
  costE : ComputableInPolyTime (fun p : α × List Bool => extend p.1 p.2) (encProd enc encBits) encBits
  realizes : ∀ a, Realizes (n a) (k a) (fun u => F (a,u)) (D a) (extend a)
```

**Mathematics**  A uniform network has efficient size, description and extension algorithms plus exact semantics.

**Reading Lean**  Read the first three fields as data and the remaining four as obligations. Realizes checks every permitted offset.

[D422](#D422)  [D423](#D423)  [D424](#D424)  [F29](#F29)  [F34](#F34)

<a id="D268"></a>
### D268   leftSize

ShortUniform.lean   37

```lean
def leftSize (a : Input) := 1 + width a + width a
```

**Mathematics**  A left record uses one color and two name fields.

**Reading Lean**  The width in this formula is twice the vertex width.

[D046](#D046)  [D141](#D141)

<a id="D269"></a>
### D269   leftOut

ShortUniform.lean   31–33

```lean
def leftOut (a : Input) (s : Name) :=
  checkL a s :: flagA a s :: flagT a s :: flagD a s ::
    (outL a s false false ++ (outL a s true false ++ outL a s false true))
```

**Mathematics**  The left outputs are validity, flags A, T and D, then three possible dart names.

**Reading Lean**  The three calls correspond in order to 00, 10 and 01. The validity bit protects the meaning of the other outputs.

[D046](#D046)  [D082](#D082)  [D316](#D316)  [D324](#D324)  [D325](#D325)  [D425](#D425)  [D426](#D426)

<a id="D270"></a>
### D270   rightSize

ShortUniform.lean   38

```lean
def rightSize (a : Input) := 3 + width a + width a + width a
```

**Mathematics**  A right record uses three indicators and three names.

**Reading Lean**  The first two bits specify a color. The third is fixed by them.

[D046](#D046)  [D141](#D141)

<a id="D271"></a>
### D271   rightOut

ShortUniform.lean   34–35

```lean
def rightOut (a : Input) (s : Name) :=
  checkR a s :: (outR a s false ++ outR a s true)
```

**Mathematics**  The right outputs give validity and two recoverable left names.

**Reading Lean**  False selects the tail. True selects the ordered edge.

[D046](#D046)  [D082](#D082)  [D427](#D427)  [D428](#D428)

<a id="D272"></a>
### D272   Double.Marked.output

DoubleTour.lean   99–100

```lean
def output {p : List ℕ} (ho : AllOdd M.graph) (h : M.Route p) : Instance :=
  ⟨(M.doubled,splice p),M.odd ho,M.splice_valid h⟩
```

**Mathematics**  Package the doubled graph and spliced tour as a valid instance.

**Reading Lean**  The proofs certify odd degrees and the supplied tour.

[D034](#D034)  [D051](#D051)  [D052](#D052)  [D107](#D107)  [D111](#D111)  [D214](#D214)  [D215](#D215)  [D429](#D429)  [F03](#F03)

<a id="D273"></a>
### D273   Double.Input.p

DoublePoly.lean   24

```lean
p : List ℕ
```

**Mathematics**  Take the given marked route's vertex list.

**Reading Lean**  This field supplies the data for splicing.

[D102](#D102)

<a id="D274"></a>
### D274   Double.Input.odd

DoublePoly.lean   25

```lean
odd : AllOdd M.graph
```

**Mathematics**  Certify that the graph before doubling is odd throughout.

**Reading Lean**  The predicate applies to the underlying graph.

[D051](#D051)  [D102](#D102)  [D106](#D106)  [D107](#D107)

<a id="D275"></a>
### D275   Double.Input.route

DoublePoly.lean   26

```lean
route : M.Route p
```

**Mathematics**  Certify that the list crosses the mark at closure.

**Reading Lean**  The proof refers to the stored graph and list.

[D102](#D102)  [D106](#D106)  [D215](#D215)  [D273](#D273)

<a id="D276"></a>
### D276   Double.Marked.recover

DoubleTour.lean   161

```lean
def recover (p q : List ℕ) := project (select p q) q
```

**Mathematics**  Project the side selected by comparison with the given route.

**Reading Lean**  The chosen side provides a changed marked cycle on valid answers.

[D214](#D214)  [D430](#D430)  [D431](#D431)

<a id="D277"></a>
### D277   unpack

ShortRecords.lean   157

```lean
def unpack (a : Input) (s : Name) := (s.drop 1).take a.1
```

**Mathematics**  Read an original vertex from the key.

**Reading Lean**  Drop its leading bit and retain the input width when enough bits are present.

[D046](#D046)  [D082](#D082)  [F02](#F02)

<a id="D278"></a>
### D278   Realization.read

ShortReduction.lean   53

```lean
read : Known × Code → Name
```

**Mathematics**  Read a name from a state code.

**Reading Lean**  The accompanying known instance specifies the wiring.

[D073](#D073)  [D082](#D082)  [D087](#D087)  [D365](#D365)

<a id="D279"></a>
### D279   Hub.Wiring.decode

HubState.lean   86–88

```lean
def decode (p : List ℕ) : Code :=
  ((W.P.filter (fun z => (tourGraph p).adjBool W.h z)).getD 0 0,
   W.G.edges.filter (fun e => !(tourGraph p).adjBool e.1 e.2))
```

**Mathematics**  Decode the chosen port and missing core edges from a tour.

**Reading Lean**  Filtering detects the hub neighbor and absent core edges.

[D087](#D087)  [D193](#D193)  [D195](#D195)  [D196](#D196)  [D330](#D330)  [D432](#D432)  [F04](#F04)  [F09](#F09)

<a id="D280"></a>
### D280   Tape.stop

ShortTape.lean   13

```lean
def stop := 0 + leftSize z.val + M.left.k z
```

**Mathematics**  The last left gate lies after the raw record and its extension.

**Reading Lean**  The offset starts at zero, so the final occupied address equals the length.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D268](#D268)  [D269](#D269)  [D281](#D281)  [D323](#D323)

<a id="D281"></a>
### D281   Pairing.Net.Uniform.k

Net.lean   44

```lean
k : α → ℕ
```

**Mathematics**  The gate count is a function of the instance.

**Reading Lean**  This projection belongs to Uniform. Its polynomial bound is expressed with unary output.

[D267](#D267)

<a id="D282"></a>
### D282   Networks.right

ShortUniform.lean   49

```lean
right : RightNet
```

**Mathematics**  Project the right lookup family.

**Reading Lean**  This is a field of Networks. It is specialized to right records.

[D045](#D045)  [D146](#D146)

<a id="D283"></a>
### D283   SmithReduction.encodeOp

RawStatement.lean   64–66

```lean
def encodeOp : Op ↪ List Bool :=
  ⟨fun op => unary (tag op), unary.injective.comp (show Function.Injective tag by decide)⟩
```

**Mathematics**  Encode an operation by its unary tag.

**Reading Lean**  The finite injectivity check separates different operations.

[D154](#D154)  [D433](#D433)

<a id="D284"></a>
### D284   SmithReduction.adjacent

RawStatement.lean   106–108

```lean
def adjacent (a : Input) (u v : List Bool) : Bool :=
  decide (u ≠ v ∧ (left a u = v ∨ right a u = v) ∧ (left a v = u ∨ right a v = u))
```

**Mathematics**  Connect distinct names if each proposes the other.

**Reading Lean**  Both disjunctions are required, ruling out unilateral proposals.

[D056](#D056)  [D285](#D285)  [D286](#D286)

<a id="D285"></a>
### D285   SmithReduction.left

RawStatement.lean   100–101

```lean
def left (a : Input) (u : List Bool) := proposal a.1 a.2.1 u
```

**Mathematics**  Compute the first proposed neighbor.

**Reading Lean**  The width and first circuit specify the proposal.

[D056](#D056)  [D153](#D153)  [D434](#D434)

<a id="D286"></a>
### D286   SmithReduction.right

RawStatement.lean   103–104

```lean
def right (a : Input) (u : List Bool) := proposal a.1 a.2.2 u
```

**Mathematics**  Compute the second proposed neighbor.

**Reading Lean**  The second circuit receives the same word and width.

[D056](#D056)  [D153](#D153)  [D434](#D434)

<a id="D287"></a>
### D287   Rotate.guard

PathLeaf.lean   14–15

```lean
def guard (x : Instance) (w : List Bool) :=
  test x (read x w) && decide (name x (read x w) = w)
```

**Mathematics**  Accept a port string only if legal and equal to its re-encoding.

**Reading Lean**  The round trip also rules out an ordinary name for the reserved origin.

[D034](#D034)  [D069](#D069)  [D135](#D135)  [D435](#D435)

<a id="D288"></a>
### D288   Rotate.turn

Rotation.lean   24

```lean
def turn (p : List ℕ) (i : ℕ) := p.take (i+1) ++ (p.drop (i+1)).reverse
```

**Mathematics**  Reverse the suffix strictly after the pivot.

**Reading Lean**  Take retains the pivot. The old endpoint becomes its next vertex.



<a id="D289"></a>
### D289   Rotate.center

PivotCount.lean   78

```lean
def center (l : List ℕ) := l.getD (l.length/2) 0
```

**Mathematics**  Select the entry at half the list length, rounded down.

**Reading Lean**  For an odd list this is exactly the fixed point of reflection.



<a id="D290"></a>
### D290   key

ShortRecords.lean   156

```lean
def key (a : Input) (u : Name) := formL a (vertex u)
```

**Mathematics**  The key encodes a vertex as a left record.

**Reading Lean**  This combines the canonical vertex representation with its masked serialization.

[D046](#D046)  [D082](#D082)  [D436](#D436)  [D437](#D437)

<a id="D291"></a>
### D291   Slots.Node

ShortSlots.lean   11

```lean
abbrev Node := ℕ × Sel
```

**Mathematics**  A node pairs a persistent identifier with a selector.

**Reading Lean**  An identifier need not equal the physical index.

[D310](#D310)

<a id="D292"></a>
### D292   Slots.table

ShortSlots.lean   106–108

```lean
def table (M : Networks) (z : Known) : List Node :=
  [(4,chooseY M z),(0,beginX M z),(1,check M z),(2,finishC M z),(3,veto M z)] ++
  (F M z ++ G M z).map writer ++ (F M z ++ G M z).map blanker
```

**Mathematics**  Physical order starts with Y and then X.

**Reading Lean**  The first two keys are 4 and 0. Visit order still begins at X. This placement makes the shared read available.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D299](#D299)  [D304](#D304)  [D310](#D310)  [D438](#D438)  [D439](#D439)  [D440](#D440)  [D441](#D441)  [D442](#D442)  [D443](#D443)  [D444](#D444)  [D445](#D445)

<a id="D293"></a>
### D293   Slots.build

ShortStart.lean   14

```lean
def build := [(0,1),(span M z - 2,span M z - 1)] ++ pool M z (piece M z m)
```

**Mathematics**  Assemble the two outer program pairs and the stored local pieces.

**Reading Lean**  The outer pairs differ from the end pairs on the data side. Together these connect the chain.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D168](#D168)  [D446](#D446)  [D447](#D447)  [D448](#D448)

<a id="D294"></a>
### D294   Slots.modes

ShortGlobal.lean   24

```lean
def modes := modesOf (initList M z)
```

**Mathematics**  Initial modes come from the initial cell list.

**Reading Lean**  This converts an explicit finite list to a lookup by key.

[D045](#D045)  [D073](#D073)  [D449](#D449)  [D450](#D450)

<a id="D295"></a>
### D295   Visits.Action

ShortVisits.lean   9–12

```lean
inductive Action
  | route (b : Armed) (entering : Bool)
  | center (b : Sel) (target : ℕ) (rev : Bool)
```

**Mathematics**  An action either traverses a route or crosses a center.

**Reading Lean**  The Boolean in route says whether to enter. The center Boolean gives direction and the natural records its target.

[D310](#D310)  [D451](#D451)

<a id="D296"></a>
### D296   Visits.target

ShortTrace.lean   15–17

```lean
def target : List Action → ℕ → Option ℕ
  | [], _ => none
  | a::P, k => if k < cost a then marker a k else target P (k-cost a)
```

**Mathematics**  Find the target of a command in the concatenated action words.

**Reading Lean**  Subtract the length of a whole visit when skipping it. Within it, consult marker.

[D295](#D295)  [D611](#D611)  [D612](#D612)

<a id="D297"></a>
### D297   Visits.front

ShortSchedule.lean   12–14

```lean
def front : List Action :=
  [fire (cx M z), enter (chooseY M z,false), leave (beginX M z,true),
   fire (cy M z), enter (veto M z,false), fire (cv M z)]
```

**Mathematics**  Visit X, hand off to Y, then run the public veto.

**Reading Lean**  X becomes idle before Y turns. The intermediate routes keep the same relevant constraints.

[D045](#D045)  [D073](#D073)  [D295](#D295)  [D302](#D302)  [D310](#D310)  [D337](#D337)  [D338](#D338)  [D339](#D339)  [D438](#D438)  [D439](#D439)  [D442](#D442)  [D452](#D452)  [D453](#D453)

<a id="D298"></a>
### D298   Visits.writesV

ShortVisits.lean   104–105

```lean
def writesV (Q : List Gate) :=
  Q.flatMap fun g => [enter (wr g,false),leave (zr g.1,true),.center (wr g) g.1 false]
```

**Mathematics**  Each write enters a writer, retires a blank test and fires the center.

**Reading Lean**  The gate target is the address of the bit being written.

[D295](#D295)  [D310](#D310)  [D419](#D419)  [D443](#D443)  [D452](#D452)  [D453](#D453)  [D454](#D454)  [D455](#D455)

<a id="D299"></a>
### D299   Tape.F

ShortTape.lean   42

```lean
def F := F0 M z ++ RG M z
```

**Mathematics**  The forward list builds the right record then computes its lookup gates.

**Reading Lean**  Concatenation is in dependency order.

[D045](#D045)  [D073](#D073)  [D443](#D443)  [D456](#D456)  [D457](#D457)

<a id="D300"></a>
### D300   Visits.middle

ShortSchedule.lean   19

```lean
def middle := (addChecks M z).map enter ++ (removeChecks M z).map leave
```

**Mathematics**  Switch descriptions by adding checks before releasing old ones.

**Reading Lean**  The two descriptions agree on genuine incidences. The order protects all intermediate states.

[D045](#D045)  [D073](#D073)  [D295](#D295)  [D451](#D451)  [D452](#D452)  [D453](#D453)  [D458](#D458)  [D459](#D459)

<a id="D301"></a>
### D301   Visits.reverse

ShortVisits.lean   21

```lean
def reverse (P : List Action) := P.reverse.map inv
```

**Mathematics**  Reverse a schedule and invert each action.

**Reading Lean**  Reversing the list alone would leave entry and exit pointing the wrong way.

[D295](#D295)  [D460](#D460)

<a id="D302"></a>
### D302   Visits.fire

ShortVisits.lean   17

```lean
def fire (c : Center) := Action.center c.main c.target c.rev
```

**Mathematics**  A center record supplies a selector, target and direction.

**Reading Lean**  Guards justify the surrounding calculation and are not part of the emitted action.

[D202](#D202)  [D204](#D204)  [D295](#D295)  [D310](#D310)  [D347](#D347)  [D461](#D461)

<a id="D303"></a>
### D303   Steps.cc

ShortSteps.lean   169

```lean
def cc : Center := ⟨1,mains (RG M z) ++ zeros (G M z),finishC M z,false⟩
```

**Mathematics**  The closing choice targets the left color at address one.

**Reading Lean**  The guard fixes right gates and blanks the reverse targets. The script traverses this choice in reverse.

[D045](#D045)  [D073](#D073)  [D202](#D202)  [D304](#D304)  [D310](#D310)  [D336](#D336)  [D441](#D441)  [D451](#D451)  [D457](#D457)  [D462](#D462)  [D463](#D463)

<a id="D304"></a>
### D304   Tape.G

ShortTape.lean   43

```lean
def G := G0 M z ++ LG M z
```

**Mathematics**  The backward list reconstructs the left record and its gates.

**Reading Lean**  This is the forward description of the list that will later be undone.

[D045](#D045)  [D073](#D073)  [D443](#D443)  [D464](#D464)  [D465](#D465)

<a id="D305"></a>
### D305   OddPath.FitsPath

OddPath.lean   12–16

```lean
def FitsPath (m j : ℕ) (skip : ℕ → Bool) : Prop :=
  j ≤ 2*m+2 ∧ skip (2*m+2) = false ∧
  ∀ i ≤ 2*m+2, (if i = 0 then 0 else (skip (i-1)).toNat) + (skip i).toNat =
      if i = j then 0 else 1
```

**Mathematics**  Every vertex except j is incident to exactly one skipped path edge.

**Reading Lean**  The boundary terms remove fictitious edges outside the path. At j the required sum is zero.



<a id="D306"></a>
### D306   OddPath.Physical

PathPhysical.lean   159–163

```lean
def Physical (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ)
    (E : Wires V) (j : ℕ) (loop : Bool) :=
  ∀ c : Color (Site V m), Respects (wires p a M m E) c →
    ∀ q, Routed m j loop (c (.inl p)) (c ∘ leg m) q →
    Constant c ∧ ∀ i ≤ T m, q i = c (.inl p)
```

**Mathematics**  Connectivity means every compatible two-coloring is constant.

**Reading Lean**  The quantified c colors the wire network and q colors path positions. A detached circuit could take a different color.

[D078](#D078)  [D241](#D241)  [D243](#D243)  [D248](#D248)  [D466](#D466)  [D467](#D467)  [D468](#D468)  [D469](#D469)  [D470](#D470)

<a id="D307"></a>
### D307   Tape.rename

Weave.lean   13–14

```lean
def rename (b : V → U) (E : Wires V) : Wires U :=
  E.map fun e => (b e.1, b e.2)
```

**Mathematics**  Relabel both endpoints of every edge.

**Reading Lean**  Mapping preserves the number and order of edges.

[D248](#D248)

<a id="D308"></a>
### D308   Pairing.step

Pairing.lean   26–27

```lean
def step (ws : Wiring) (cmd : Wire) : Wiring :=
  (0,cmd.1) :: (partner 0 ws,cmd.2) :: removeAt cmd.1 (removeAt 0 ws)
```

**Mathematics**  A pivot exchanges the connections at zero and the requested label.

**Reading Lean**  The two new pairs use the old mate of zero. removeAt deletes the displaced pairs.

[D079](#D079)  [D240](#D240)  [D471](#D471)  [D472](#D472)

<a id="D309"></a>
### D309   Slots.chunk

ShortLine.lean   21–22

```lean
def chunk (v : Setting) (i : ℕ) : Wiring :=
  rename (far (left M z i) 26) (localData v (resolve M z i))
```

**Mathematics**  Embed one local data matching into its assigned interval.

**Reading Lean**  The far convention sends local zero to the far end of this interval.

[D045](#D045)  [D073](#D073)  [D076](#D076)  [D240](#D240)  [D307](#D307)  [D473](#D473)  [D474](#D474)  [D475](#D475)  [D476](#D476)

<a id="D310"></a>
### D310   Steps.Sel

ShortSteps.lean   13

```lean
abbrev Sel := Lit × Lit × Lit × Lit
```

**Mathematics**  A selector consists of four signed literals.

**Reading Lean**  The tuple is ordered a, t, x, y. Physical read order is t, x, a, y.

[D419](#D419)

<a id="D311"></a>
### D311   Pairing.Schedule.Script

HubSchedule.lean   20

```lean
abbrev Script := List Op
```

**Mathematics**  A symbolic script is a finite list of operations.

**Reading Lean**  Commands become concrete only after resolving any mate references.

[D312](#D312)

<a id="D312"></a>
### D312   Pairing.Schedule.Op

HubSchedule.lean   19

```lean
abbrev Op := (Bool × Bool) × Wire
```

**Mathematics**  Each operation gives two reference flags and a pair of labels.

**Reading Lean**  Each flag independently chooses a label or its current mate.

[D079](#D079)

<a id="D313"></a>
### D313   Pairing.Schedule.push

HubSchedule.lean   34–36

```lean
def push (s : Wiring × Wiring) (op : Op) : Wiring × Wiring :=
  let c := resolve s.1 op
  (step s.1 c, c :: s.2)
```

**Mathematics**  One compiler step resolves, executes and saves a command.

**Reading Lean**  The same current matching is used to resolve both endpoints before updating it.

[D079](#D079)  [D240](#D240)  [D308](#D308)  [D312](#D312)  [D477](#D477)

<a id="D314"></a>
### D314   Visits.emit

ShortLength.lean   17–19

```lean
def emit (p : ℕ) (a : Action) : Script :=
  visit p (p+26) (_root_.SmithOdd.Tape.rename (shift p) (localWord a))
```

**Mathematics**  Translate and frame the local word in its 26-contact interval.

**Reading Lean**  The offset p comes from the block address. The other endpoint is p+26.

[D295](#D295)  [D307](#D307)  [D311](#D311)  [D478](#D478)  [D479](#D479)  [D480](#D480)

<a id="D315"></a>
### D315   Slots.indexed

ShortAddresses.lean   146–147

```lean
def indexed :=
  (program M z).map (fun j => (left M z j.1,j.2))
```

**Mathematics**  Convert persistent job keys to physical offsets.

**Reading Lean**  The action is retained as the second component.

[D045](#D045)  [D073](#D073)  [D295](#D295)  [D474](#D474)  [D481](#D481)  [D482](#D482)

<a id="D316"></a>
### D316   checkL

ShortRecords.lean   35–36

```lean
def checkL (a : Input) (s : Name) : Bool :=
  validL a (getL a s) && (s == formL a (getL a s))
```

**Mathematics**  Validate the left object and require exact canonical spelling.

**Reading Lean**  Re-encoding catches illegal unused bits as well as length discrepancies.

[D046](#D046)  [D082](#D082)  [D318](#D318)  [D436](#D436)  [D483](#D483)

<a id="D317"></a>
### D317   before

ShortIncidence.lean   47–48

```lean
def before (a : Input) (l : Point) (x y : Bool) :=
  Dart.allowed (opt1 a l) (opt2 a l) x y
```

**Mathematics**  Test whether the chosen two-bit color is among the offers.

**Reading Lean**  The selector uses the two local dart colors rather than enumerating neighbors globally.

[D046](#D046)  [D484](#D484)  [D485](#D485)  [D486](#D486)  [D487](#D487)

<a id="D318"></a>
### D318   getL

ShortRecords.lean   27–28

```lean
def getL (a : Input) (s : Name) : Point :=
  (getC s,peel a (if getC s then (s.drop 1).drop (width a) else (s.drop 1).take (width a)))
```

**Mathematics**  Decode a left record by selecting a field with the color bit.

**Reading Lean**  After dropping the header, select one name of double width and split it in half.

[D046](#D046)  [D082](#D082)  [D141](#D141)  [D484](#D484)  [D488](#D488)  [D489](#D489)  [D490](#D490)

<a id="D319"></a>
### D319   after

ShortIncidence.lean   50–51

```lean
def after (a : Input) (l : Point) (x y : Bool) :=
  before a l x y && !(leaf a l && x)
```

**Mathematics**  Remove the leaf choice whose x bit is set.

**Reading Lean**  Given an allowed code, x being true means precisely color one. Real leaf darts never have that color.

[D046](#D046)  [D317](#D317)  [D484](#D484)  [D491](#D491)

<a id="D320"></a>
### D320   Undirected.fstN

LeafSource.lean   27

```lean
def fstN (z : Input × Name) : Name := evalCircuitCode z.1.1 z.1.2.1 z.2
```

**Mathematics**  Evaluate the first neighbor proposal at the requested width.

**Reading Lean**  The paired input supplies the instance and the current name.

[D046](#D046)  [D082](#D082)  [F02](#F02)  [F22](#F22)

<a id="D321"></a>
### D321   Undirected.sndN

LeafSource.lean   28

```lean
def sndN (z : Input × Name) : Name := evalCircuitCode z.1.1 z.1.2.2 z.2
```

**Mathematics**  Evaluate the second proposal in exactly the same format.

**Reading Lean**  The two projections select different circuits from the source triple.

[D046](#D046)  [D082](#D082)  [F02](#F02)  [F22](#F22)

<a id="D322"></a>
### D322   Pairing.Net.Uniform.extend

Net.lean   46

```lean
extend : α → List Bool → List Bool
```

**Mathematics**  The extension algorithm computes all intermediate gate values.

**Reading Lean**  The fixed input is followed by the raw bit string. Realizes determines the extension uniquely at the correct width.

[D267](#D267)

<a id="D323"></a>
### D323   Networks.left

ShortUniform.lean   48

```lean
left : LeftNet
```

**Mathematics**  Project the left lookup family.

**Reading Lean**  This field is used to construct the prefix of each public tape.

[D045](#D045)  [D145](#D145)

<a id="D324"></a>
### D324   flagA

ShortUniform.lean   17–19

```lean
def flagA (a : Input) (s : Name) :=
  let l := getL a s
  (opt1 a l == 1) || (opt2 a l == 1)
```

**Mathematics**  Flag A reports whether color one is offered.

**Reading Lean**  The disjunction checks both possible slots. At a leaf it sees the artificial option.

[D046](#D046)  [D082](#D082)  [D318](#D318)  [D484](#D484)  [D486](#D486)  [D487](#D487)

<a id="D325"></a>
### D325   flagT

ShortUniform.lean   21–23

```lean
def flagT (a : Input) (s : Name) :=
  let l := getL a s
  (opt1 a l == 2) || (opt2 a l == 2)
```

**Mathematics**  Flag T reports whether color two is offered.

**Reading Lean**  The same two slots are compared with a different value in Fin 3.

[D046](#D046)  [D082](#D082)  [D318](#D318)  [D324](#D324)  [D484](#D484)  [D486](#D486)  [D487](#D487)

<a id="D326"></a>
### D326   Hub.neighborhood

HubTour.lean   76–77

```lean
def neighborhood (G : Graph) (x : ℕ) :=
  G.vertices.toFinset.filter fun y => G.adjBool x y
```

**Mathematics**  Form the finite set of listed neighbors.

**Reading Lean**  Converting to a set prevents double counting.

[F03](#F03)  [F04](#F04)  [F14](#F14)

<a id="D327"></a>
### D327   Hub.Layout.core

Hub.lean   21

```lean
core : Finset ℕ
```

**Mathematics**  Extract the set of core vertices.

**Reading Lean**  This domain bounds the connectivity and matching quantifiers.

[D187](#D187)

<a id="D328"></a>
### D328   Hub.Layout.CoreRespects

HubConverse.lean   185–187

```lean
def CoreRespects (L : Layout) (a : ℕ) (m : ℕ → ℕ → Prop) (f : ℕ → Bool) :=
  (∀ x ∈ L.core, ∀ y ∈ L.core, L.M.graph.toSimpleGraph.Adj x y → ¬m x y → f x = f y) ∧
  (∀ z ∈ L.ports, f (L.tie a z) = f (L.tie a (L.mate z)))
```

**Mathematics**  Require a color to be constant along surviving core connections.

**Reading Lean**  The clauses cover ordinary edges and connections through ports.

[D107](#D107)  [D187](#D187)  [D188](#D188)  [D225](#D225)  [D327](#D327)  [D492](#D492)  [D493](#D493)  [F13](#F13)

<a id="D329"></a>
### D329   Hub.Wiring.expanded

HubGraph.lean   80–83

```lean
def expanded : Graph :=
  ⟨W.h :: (W.G.vertices ++ W.P),
   (W.h,W.s) :: (W.G.edges ++ W.P.map (fun z => (W.h,z)) ++
     W.P.map (fun z => (z,W.mate z)) ++ W.P.map (fun z => (z,W.attach z)))⟩
```

**Mathematics**  Expand the core by the hub, its marked edge and ports.

**Reading Lean**  The constructed lists record all new incidences.

[D193](#D193)  [D195](#D195)  [D196](#D196)  [D197](#D197)  [D198](#D198)  [D330](#D330)  [D331](#D331)  [F03](#F03)  [F09](#F09)  [F14](#F14)

<a id="D330"></a>
### D330   Hub.Wiring.h

HubGraph.lean   59

```lean
h : ℕ
```

**Mathematics**  Read the hub label.

**Reading Lean**  It is the common endpoint of the spokes.

[D193](#D193)

<a id="D331"></a>
### D331   Hub.Wiring.s

HubGraph.lean   60

```lean
s : ℕ
```

**Mathematics**  Read the start vertex.

**Reading Lean**  The edge from the hub to this vertex is marked.

[D193](#D193)

<a id="D332"></a>
### D332   Geometry.Frame.PairedEnds

Unspliced.lean   47–51

```lean
structure PairedEnds (F : Frame) where
  W : Pairing.Wiring
  D : Pairing.Wiring
  cover : Pairing.Layout F.ends W D
  clean : ¬ Detached F.ends (W ++ D)
```

**Mathematics**  A paired frame supplies wire lists, coverage and cleanliness.

**Reading Lean**  These conditions justify turning pairings into a graph.

[D079](#D079)  [D231](#D231)  [D232](#D232)  [D240](#D240)  [D351](#D351)  [D494](#D494)

<a id="D333"></a>
### D333   Geometry.Frame.expand

HubExpansion.lean   37–67

```lean
def expand (h : (Network.ends E).Perm F.ends) : Hub.Wiring where
  G := F.core
  h := 1
  s := 0
  P := F.ports
  mate v := port (partner (decode v) E)
  attach v := F.atCore (decode v)
  start := F.B.zero_core
  fresh := F.one_out
  outside x hx := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    intro hh
    have := F.B.even_label hh
    unfold port at this; omega
  hub_free := by simp [ports,port]
  edges _ _ := F.endpoints
  mate_mem x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,port_mem]
    exact h.mem_iff.mp (Pairing.endpoints (partner_mem (h.mem_iff.mpr ha))).2
  mate_ne x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,ne_eq,injective.eq_iff]
    exact partner_ne (h.nodup_iff.mpr F.nd) (h.mem_iff.mpr ha)
  mate_inv x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,back,partner_inv (h.nodup_iff.mpr F.nd) (h.mem_iff.mpr ha)]
  attach_mem x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back]; exact F.ends_core ha
  cubic _ hx := F.degree hx
```

**Mathematics**  Realize a pairing by physical hub wiring.

**Reading Lean**  Each end becomes a port. Partner and attachment determine its two non-hub neighbors. The proof fields certify the required graph invariants.

[D193](#D193)  [D231](#D231)  [D232](#D232)  [D234](#D234)  [D236](#D236)  [D240](#D240)  [D246](#D246)  [D247](#D247)  [D250](#D250)  [D326](#D326)  [D386](#D386)  [D471](#D471)  [D495](#D495)  [D496](#D496)  [D497](#D497)  [D498](#D498)  [D499](#D499)  [F03](#F03)  [F09](#F09)  [F14](#F14)

<a id="D334"></a>
### D334   Geometry.Frame.PairedEnds.pairs

Unspliced.lean   55

```lean
def pairs := compress A.W A.D
```

**Mathematics**  Compress alternating paths to pairs of exposed ends.

**Reading Lean**  The two lists play different roles in compression.

[D231](#D231)  [D240](#D240)  [D332](#D332)  [D500](#D500)  [D501](#D501)  [D502](#D502)

<a id="D335"></a>
### D335   Geometry.assembled

Coverage.lean   74–75

```lean
theorem assembled : Pairing.Layout (frame M z).ends (skeleton M z) (bridges M z)
```

**Mathematics**  The skeleton and bridges have precisely the required boundary.

**Reading Lean**  The layout theorem counts endpoint occurrences by a permutation.

[D045](#D045)  [D073](#D073)  [D115](#D115)  [D127](#D127)  [D232](#D232)  [D249](#D249)  [D351](#D351)

<a id="D336"></a>
### D336   Steps.Guard

ShortSteps.lean   15

```lean
abbrev Guard := List Armed
```

**Mathematics**  A guard is a list of armed constraints.

**Reading Lean**  Semantically the constraints must hold simultaneously.

[D451](#D451)

<a id="D337"></a>
### D337   Steps.cx

ShortSteps.lean   166

```lean
def cx : Center := ⟨x M z,source M z,beginX M z,false⟩
```

**Mathematics**  The first private center targets x.

**Reading Lean**  It uses the source guard and the X block in the forward direction.

[D045](#D045)  [D073](#D073)  [D202](#D202)  [D310](#D310)  [D336](#D336)  [D439](#D439)  [D503](#D503)  [D504](#D504)

<a id="D338"></a>
### D338   Steps.cy

ShortSteps.lean   167

```lean
def cy : Center := ⟨y M z,source M z,chooseY M z,false⟩
```

**Mathematics**  The second private center targets y.

**Reading Lean**  Its guard is the same source guard as for X.

[D045](#D045)  [D073](#D073)  [D202](#D202)  [D310](#D310)  [D336](#D336)  [D438](#D438)  [D504](#D504)  [D505](#D505)

<a id="D339"></a>
### D339   Steps.cv

ShortSteps.lean   168

```lean
def cv : Center := ⟨0,(chooseY M z,true) :: source M z,veto M z,false⟩
```

**Mathematics**  The public center has target zero.

**Reading Lean**  The guard adds the new Y test to the source constraints. Zero is reserved and names no stored ring.

[D045](#D045)  [D073](#D073)  [D202](#D202)  [D310](#D310)  [D336](#D336)  [D438](#D438)  [D442](#D442)  [D451](#D451)  [D504](#D504)

<a id="D340"></a>
### D340   Steps.writes

ShortSteps.lean   111–113

```lean
def writes (H : Guard) : List Gate → List Center
  | [] => []
  | g :: Q => writeCenter H g Q :: writes (H ++ [(wr g,true)]) Q
```

**Mathematics**  Produce write centers for a list of gates.

**Reading Lean**  Recursion processes the list under the accumulated condition.

[D202](#D202)  [D310](#D310)  [D336](#D336)  [D443](#D443)  [D451](#D451)  [D454](#D454)  [D645](#D645)

<a id="D341"></a>
### D341   Steps.away

ShortSteps.lean   164

```lean
def away : Guard := [(veto M z,true),(chooseY M z,true),(check M z,true)] ++ mains (LG M z)
```

**Mathematics**  Form the outward guard from control tests and left-side main blocks.

**Reading Lean**  Each pair specifies a test and required truth value.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D336](#D336)  [D438](#D438)  [D440](#D440)  [D442](#D442)  [D462](#D462)  [D465](#D465)

<a id="D342"></a>
### D342   Steps.undo

ShortSteps.lean   95

```lean
def undo (L : List Center) := L.reverse.map flip
```

**Mathematics**  Undo operations in reverse order.

**Reading Lean**  Reverse changes order and map flips each center.

[D202](#D202)  [D506](#D506)

<a id="D343"></a>
### D343   Steps.back

ShortSteps.lean   165

```lean
def back : Guard := (finishC M z,true) :: mains (RG M z)
```

**Mathematics**  Form the return guard.

**Reading Lean**  The finish test precedes the right-side main tests.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D336](#D336)  [D441](#D441)  [D451](#D451)  [D457](#D457)  [D462](#D462)

<a id="D344"></a>
### D344   Steps.ready

ShortSteps.lean   25

```lean
def ready (v : Setting) (H : Guard) := ∀ e ∈ H, eval v e.1 e.2 = true
```

**Mathematics**  Require every signed guard condition to hold.

**Reading Lean**  Universal membership makes the empty guard succeed.

[D076](#D076)  [D310](#D310)  [D336](#D336)  [D451](#D451)  [D507](#D507)

<a id="D345"></a>
### D345   Steps.Center.guard

ShortSteps.lean   59

```lean
guard : Guard
```

**Mathematics**  Read the surrounding conditions of a center.

**Reading Lean**  Its main test is stored separately.

[D202](#D202)  [D336](#D336)

<a id="D346"></a>
### D346   Steps.seen

ShortSteps.lean   22–23

```lean
def seen (v : Setting) (b : Sel) (w : Wiring) :=
  Fast.judge (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1) (Block.read v b.2.2.2) w
```

**Mathematics**  Judge a block from four input reads and the prescribed observation.

**Reading Lean**  Nested projections unpack the arguments.

[D076](#D076)  [D240](#D240)  [D310](#D310)  [D419](#D419)  [D508](#D508)  [D509](#D509)

<a id="D347"></a>
### D347   Steps.Center.main

ShortSteps.lean   60

```lean
main : Sel
```

**Mathematics**  Project the selector that actually changes.

**Reading Lean**  This field separates the active block from the surrounding guard.

[D202](#D202)  [D310](#D310)

<a id="D348"></a>
### D348   Fast.thirdRow

Routes.lean   28

```lean
def thirdRow := step left (5,4)
```

**Mathematics**  Specify the observation used at the third row.

**Reading Lean**  The step formula acts on the indicated ordered pair.

[D240](#D240)  [D308](#D308)  [D510](#D510)

<a id="D349"></a>
### D349   Geometry.Diagram.paired

Interface.lean   115–116

```lean
def paired : (frame M z).PairedEnds :=
  ⟨P.W,P.D,P.cover,(P.placed (supplied M z)).clean⟩
```

**Mathematics**  Extract paired ends from a diagram.

**Reading Lean**  The supplied placement provides the cleanliness proof.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D115](#D115)  [D209](#D209)  [D231](#D231)  [D232](#D232)  [D240](#D240)  [D332](#D332)  [D351](#D351)  [D494](#D494)  [D511](#D511)  [D512](#D512)  [D513](#D513)

<a id="D350"></a>
### D350   Geometry.phases

PhaseIO.lean   34–35

```lean
def phases (q : Known × Code) : Name :=
  ((board M q.1).decode q.2).2.tail.map (!·)
```

**Mathematics**  Decode the visible phases of a code.

**Reading Lean**  Omit the parent and negate the remaining bits to recover tape convention.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D117](#D117)  [D514](#D514)

<a id="D351"></a>
### D351   Pairing.Layout

Splice.lean   16–19

```lean
structure Layout (S : List ℕ) (W D : Wiring) : Prop where
  distinct : (ends W).Nodup
  cover : (ends W).Perm (ends D ++ S)
```

**Mathematics**  Skeleton ends are distinct and consist of bridge ends and exposed ends.

**Reading Lean**  Permutation equality counts occurrences, strengthening set equality.

[D240](#D240)  [D247](#D247)

<a id="D352"></a>
### D352   Geometry.runPath

Interface.lean   33–34

```lean
def runPath (a : ℕ) (v : Move) (b : ℕ → Bool) :=
  PathOK M z (assignment M z b) (position v) (decide (a = 1)) (OddPath.omitEdge (position v))
```

**Mathematics**  Interpret a frame opening as the corresponding path test.

**Reading Lean**  The call translates flags, the hole and the omitted edge into path parameters.

[D045](#D045)  [D073](#D073)  [D077](#D077)  [D081](#D081)  [D113](#D113)  [D515](#D515)  [D516](#D516)

<a id="D353"></a>
### D353   Geometry.Frame.Matching

LocalCover.lean   23–24

```lean
def Matching (A : F.PairedEnds) (a : ℕ) (d : Code) :=
  A.wiring.layout.MatchingExcept (state d).missing (F.atCore a)
```

**Mathematics**  Require the omitted edges to match all but the selected attachment.

**Reading Lean**  This isolates the degree requirement before checking connectivity.

[D087](#D087)  [D089](#D089)  [D091](#D091)  [D121](#D121)  [D190](#D190)  [D200](#D200)  [D231](#D231)  [D236](#D236)  [D332](#D332)

<a id="D354"></a>
### D354   Geometry.Lift

Interface.lean   69–77

```lean
def Lift (F : Frame) (W : Pairing.Wiring) (a : ℕ) (m : ℕ → ℕ → Prop)
    (C : ChordRing) (E : Window) (w : Pairing.Wiring) :=
  ∀ g h : Color ℕ, (∀ i < C.r, g (E.port i) = h i) → E.allows g → Respects w h →
    ∃ u t : Color ℕ, F.kept m u ∧ Respects W t ∧
      (∀ x ∈ F.ends, t x = u (F.redirect a x)) ∧
      (Within F.core.vertices u (u 0) → Within (Network.ends W) t (u 0) →
       (∀ i < E.width, g i = h 0) ∧ ∀ i < C.r+C.n, h i = h 0)
```

**Mathematics**  Compatible local and exterior colorings lift to a global coloring.

**Reading Lean**  If the global coloring is constant, both inputs must have been constant. This implication lets local disconnection survive assembly.

[D231](#D231)  [D232](#D232)  [D240](#D240)  [D241](#D241)  [D242](#D242)  [D243](#D243)  [D244](#D244)  [D245](#D245)  [D246](#D246)  [D247](#D247)  [D394](#D394)  [D395](#D395)  [D402](#D402)  [D404](#D404)  [D405](#D405)  [D517](#D517)  [D518](#D518)  [F14](#F14)

<a id="D355"></a>
### D355   Hub.SmallChain.ring

EightChain.lean   94

```lean
ring : ChordRing
```

**Mathematics**  Read the chorded ring belonging to a chain.

**Reading Lean**  The ring carries the local wiring used by the obstruction.

[D406](#D406)  [D517](#D517)

<a id="D356"></a>
### D356   Geometry.activeW

Interface.lean   86–88

```lean
def activeW (v : Move) (d : Code) :=
  let B := (board M z).read d
  (chain M z v.ring).ring.physical v.slot ((frame M z).chordBit d v.ring) (B.bit v.ring)
```

**Mathematics**  Compute the wires surviving in an active ring.

**Reading Lean**  The board reads the code at the chosen slot with the chord information.

[D045](#D045)  [D073](#D073)  [D087](#D087)  [D113](#D113)  [D115](#D115)  [D117](#D117)  [D118](#D118)  [D239](#D239)  [D240](#D240)  [D256](#D256)  [D355](#D355)  [D519](#D519)  [D520](#D520)  [D521](#D521)  [D522](#D522)  [D523](#D523)

<a id="D357"></a>
### D357   Transport.tape

TapeTransport.lean   14

```lean
def tape (u : Name) := publicTape M z (key z.val u)
```

**Mathematics**  Encode a leaf as a public tape via its key.

**Reading Lean**  The known instance fixes the compiler.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D086](#D086)  [D290](#D290)

<a id="D358"></a>
### D358   Transport.vertexOf

TapeTransport.lean   15

```lean
def vertexOf (w : Name) := unpack z.val (w.take (leftSize z.val))
```

**Mathematics**  Recover a vertex from the left prefix of a tape.

**Reading Lean**  Unpack strips the extra key information.

[D046](#D046)  [D073](#D073)  [D082](#D082)  [D084](#D084)  [D268](#D268)  [D277](#D277)

<a id="D359"></a>
### D359   Layout.tour

MarkedTapes.lean   15

```lean
def tour (w : Name) := (P.wires z).order (P.place (z,w))
```

**Mathematics**  Traverse the state obtained by placing a word.

**Reading Lean**  Order turns a selected graph into a vertex list.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D110](#D110)  [D207](#D207)  [D363](#D363)  [D368](#D368)

<a id="D360"></a>
### D360   Layout.readTour

MarkedTapes.lean   14

```lean
def readTour (p : List ℕ) := P.phases (z,(P.wires z).decode p)
```

**Mathematics**  Read the visible word of a tour.

**Reading Lean**  First decode the wiring, then extract phases.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D110](#D110)  [D207](#D207)  [D279](#D279)  [D369](#D369)

<a id="D361"></a>
### D361   Geometry.Links

Bridges.lean   18–29

```lean
structure Links (D : Pairing.Wiring) : Prop where
  ports : (ends D).Perm (junctions M z)
  first : ∀ t, Respects D t → ∀ i ∈ markers M z,
    t ((board M z).pos 0 i) = palette t i 1
  read : ∀ b t, Respects D t → agrees M z b (t ∘ (board M z).pos 0) (palette t) →
    Respects (Data M z b) (t ∘ contact)
  write : ∀ b f g, Respects (Data M z b) f →
    ∃ p, agrees M z b g p ∧ Bridges M z D f g p
  uniform : ∀ b t c, Respects D t → agrees M z b (t ∘ (board M z).pos 0) (palette t) →
    (∀ i < Slots.span M z, t (contact i) = c) →
    (∀ i ∈ markers M z, t ((board M z).pos 0 i) = c) →
    Within (bankPins M z) t c
```

**Mathematics**  Links specify the boundary and behavior of bridges.

**Reading Lean**  The read and write clauses transfer colorings. Uniformity rules out a separate component hidden among the pins.

[D045](#D045)  [D073](#D073)  [D117](#D117)  [D125](#D125)  [D168](#D168)  [D240](#D240)  [D241](#D241)  [D243](#D243)  [D245](#D245)  [D247](#D247)  [D252](#D252)  [D396](#D396)  [D399](#D399)  [D524](#D524)  [D525](#D525)  [D526](#D526)  [D527](#D527)  [D528](#D528)  [D529](#D529)

<a id="D362"></a>
### D362   Geometry.passive_test

PassiveTest.lean   83–88

```lean
theorem passive_test (h : Links M z D) (hv : (frame M z).Hole a v)
    (hd : v.Valid (board M z)) (hr : v.ring = 0) (hb : b 0 = true) :
    (frame M z).Test (skeleton M z ++ D) a (state ((frame M z).write a v b)).missing ↔
      runPath M z a v b
```

**Mathematics**  For a parent hole the physical connectivity test agrees with the path computation.

**Reading Lean**  Links and the normalized flag let one replace the other rings by their signals.

[D045](#D045)  [D073](#D073)  [D091](#D091)  [D113](#D113)  [D114](#D114)  [D115](#D115)  [D116](#D116)  [D117](#D117)  [D118](#D118)  [D119](#D119)  [D121](#D121)  [D122](#D122)  [D240](#D240)  [D249](#D249)  [D352](#D352)  [D361](#D361)

<a id="D363"></a>
### D363   Hub.Wiring.order

HubState.lean   163

```lean
def order (d : Code) := Walk.traverse (W.selectedGraph d) W.h W.s
```

**Mathematics**  Traverse the selected graph starting with the marked edge.

**Reading Lean**  The hub and start determine the orientation.

[D087](#D087)  [D193](#D193)  [D330](#D330)  [D331](#D331)  [D530](#D530)  [D531](#D531)

<a id="D364"></a>
### D364   Hub.Wiring.odd

HubGraph.lean   235

```lean
theorem odd : AllOdd W.expanded
```

**Mathematics**  Every vertex of the expanded wiring has odd degree.

**Reading Lean**  The wiring invariants imply the SMITH degree promise.

[D051](#D051)  [D193](#D193)  [D329](#D329)

<a id="D365"></a>
### D365   Realization

ShortReduction.lean   48–56

```lean
structure Realization where
  wires : Known → Wiring
  emit : Known → Name → Code
  read : Known × Code → Name
  exactStates : ∀ z d, (state d).Valid (wires z).layout ↔
    ∃ s, change z.val s true false ∧ state d = state (emit z s)
  inverse : ∀ z d s, change z.val s true false → state d = state (emit z s) → read (z,d) = s
```

**Mathematics**  A realization turns names into graph codes and reads names back.

**Reading Lean**  The record ties these operations to the validity predicate.

[D046](#D046)  [D073](#D073)  [D082](#D082)  [D083](#D083)  [D084](#D084)  [D087](#D087)  [D088](#D088)  [D089](#D089)  [D091](#D091)  [D093](#D093)  [D193](#D193)

<a id="D366"></a>
### D366   Realization.wires

ShortReduction.lean   51

```lean
wires : Known → Wiring
```

**Mathematics**  Read the concrete wiring of a realization.

**Reading Lean**  It varies with the normalized instance.

[D073](#D073)  [D193](#D193)  [D365](#D365)

<a id="D367"></a>
### D367   Realization.emit

ShortReduction.lean   52

```lean
emit : Known → Name → Code
```

**Mathematics**  Encode a name as a graph code.

**Reading Lean**  The compiler chooses the code for the specified input.

[D073](#D073)  [D082](#D082)  [D087](#D087)  [D365](#D365)

<a id="D368"></a>
### D368   Layout.place

ShortAdapter.lean   15

```lean
place : Known × Name → Code
```

**Mathematics**  Place a tape word on the graph.

**Reading Lean**  The result is a port with an omitted-edge list.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D207](#D207)

<a id="D369"></a>
### D369   Layout.phases

ShortAdapter.lean   16

```lean
phases : Known × Code → Name
```

**Mathematics**  Read the word stored by a code.

**Reading Lean**  The normalized input determines how to decode phases.

[D045](#D045)  [D073](#D073)  [D082](#D082)  [D087](#D087)  [D207](#D207)

<a id="D370"></a>
### D370   Double.Marked.unmarked

DoubleGraph.lean   64–65

```lean
def unmarked (e : ℕ × ℕ) : Bool :=
  decide (s(e.1,e.2) ≠ M.mark)
```

**Mathematics**  Keep an edge if it differs from the mark.

**Reading Lean**  Unordered comparison catches both orientations.

[D108](#D108)  [D214](#D214)

<a id="D371"></a>
### D371   Double.Input.sideCycle

PairedTours.lean   68–70

```lean
noncomputable def sideCycle (i : Bool) (E : cycles X.M.doubled) : markedCycles X.M :=
  let h := X.M.project_ok X.route.original E.2.choose_spec.1 i
  ⟨tourEdges (project i E.2.choose),_,h.1,h.2,rfl⟩
```

**Mathematics**  Project a doubled cycle onto one side and restore the mark in its cyclic order.

**Reading Lean**  A representative tour witnesses the projected edge set.

[D052](#D052)  [D055](#D055)  [D100](#D100)  [D102](#D102)  [D105](#D105)  [D106](#D106)  [D107](#D107)  [D108](#D108)  [D111](#D111)  [D430](#D430)

<a id="D372"></a>
### D372   Hub.Shape

HubShape.lean   51–58

```lean
structure Shape where
  children : List ℕ
  size : ℕ → ℕ
  odd : ∀ j ∈ children, j % 2 = 1
  bound : ∀ j ∈ children, j < size 0
  long : ∀ i ∈ 0 :: children, 6 ≤ size i
  even : ∀ i ∈ 0 :: children, size i % 2 = 0
  nodup : children.Nodup
```

**Mathematics**  Describe the ring dimensions before assigning labels.

**Reading Lean**  Proof fields constrain attachment parity and sizes.



<a id="D373"></a>
### D373   Hub.Shape.children

HubShape.lean   52

```lean
children : List ℕ
```

**Mathematics**  Enumerate child ring indices.

**Reading Lean**  These indices double as locations on the parent.

[D372](#D372)

<a id="D374"></a>
### D374   Hub.Shape.size

HubShape.lean   53

```lean
size : ℕ → ℕ
```

**Mathematics**  Read the size of any ring.

**Reading Lean**  Only the values on actual rings are constrained.

[D372](#D372)

<a id="D375"></a>
### D375   Geometry.Frame.first

OpenCore.lean   32

```lean
def first := F.B.pos 0 0
```

**Mathematics**  Locate the first position on the parent.

**Reading Lean**  Both coordinates are zero.

[D231](#D231)  [D234](#D234)  [D252](#D252)

<a id="D376"></a>
### D376   Geometry.Frame.tipList

OpenCore.lean   78

```lean
def tipList := F.B.children.flatMap fun i => [F.B.pos i 11,F.B.pos i 17]
```

**Mathematics**  List each child's two chord tips.

**Reading Lean**  Slots 11 and 17 are reserved and excluded from ordinary ends.

[D231](#D231)  [D234](#D234)  [D252](#D252)  [D380](#D380)

<a id="D377"></a>
### D377   Hub.Board.free

HubBoard.lean   51–52

```lean
def free := 0 :: (B.positions.filter (fun d =>
  decide (d.2 ≠ 0) && !(decide (d.1 = 0) && B.children.contains d.2))).map B.point
```

**Mathematics**  Enumerate positions available for a hole.

**Reading Lean**  The exceptional zero precedes the filtered board positions.

[D238](#D238)  [D380](#D380)  [D532](#D532)  [D533](#D533)

<a id="D378"></a>
### D378   Hub.Board.rings

HubBoard.lean   30

```lean
def rings := 0 :: B.children
```

**Mathematics**  List the parent followed by its children.

**Reading Lean**  Zero is the parent index.

[D238](#D238)  [D380](#D380)

<a id="D379"></a>
### D379   Hub.Board.size

HubBoard.lean   17

```lean
size : ℕ → ℕ
```

**Mathematics**  Recover a ring's size from a board.

**Reading Lean**  The function takes a ring index.

[D238](#D238)

<a id="D380"></a>
### D380   Hub.Board.children

HubBoard.lean   16

```lean
children : List ℕ
```

**Mathematics**  Read the child labels on a board.

**Reading Lean**  Their order also controls phase decoding.

[D238](#D238)

<a id="D381"></a>
### D381   Hub.Shape.board

HubShape.lean   70–78

```lean
def board : Board where
  children := S.children
  size := S.size
  loc i k := S.slots.idxOf (i,k)
  odd := S.odd
  bound := S.bound
  long := S.long
  even := S.even
  inj _ hi _ hk _ _ _ _ h := Prod.mk.inj ((List.idxOf_inj (S.slot_mem hi hk)).mp h)
```

**Mathematics**  Number the shape's coordinates in list order.

**Reading Lean**  Index lookup supplies a location for each slot.

[D238](#D238)  [D372](#D372)  [D373](#D373)  [D374](#D374)  [D534](#D534)  [D535](#D535)  [D536](#D536)  [D537](#D537)  [D538](#D538)

<a id="D382"></a>
### D382   Geometry.Frame.S

OpenCore.lean   10

```lean
S : Shape
```

**Mathematics**  Take the shape stored in a frame.

**Reading Lean**  The other fields add geometric constraints.

[D231](#D231)  [D372](#D372)

<a id="D383"></a>
### D383   Geometry.Frame.last

OpenCore.lean   33

```lean
def last := F.B.pos 0 F.endSlot
```

**Mathematics**  Locate the last parent position.

**Reading Lean**  The end slot is converted to a physical label.

[D231](#D231)  [D234](#D234)  [D252](#D252)  [D539](#D539)

<a id="D384"></a>
### D384   Geometry.extent

Dimensions.lean   17

```lean
def extent (a : ℕ) := if a = 0 then R M z else n M z (child M z a)
```

**Mathematics**  Use the parent length at zero and the proper child length elsewhere.

**Reading Lean**  The child index converts a marker to a tape cell.

[D045](#D045)  [D073](#D073)  [D262](#D262)  [D263](#D263)  [D409](#D409)

<a id="D385"></a>
### D385   Geometry.markers_nd

MarkerIndex.lean   86–90

```lean
theorem markers_nd : (markers M z).Nodup
```

**Mathematics**  Markers occur without repetition.

**Reading Lean**  This permits unambiguous indexing by physical label.

[D045](#D045)  [D073](#D073)  [D125](#D125)

<a id="D386"></a>
### D386   Hub.Board.core

HubBoard.lean   48–49

```lean
def core : Graph :=
  ⟨0 :: B.positions.map B.point,B.positions.map B.edge ++ B.rings.map B.link⟩
```

**Mathematics**  Make the core from board edges and ring links.

**Reading Lean**  The label zero is listed alongside the ordinary positions.

[D238](#D238)  [D378](#D378)  [D532](#D532)  [D533](#D533)  [D540](#D540)  [D541](#D541)  [F03](#F03)

<a id="D387"></a>
### D387   Geometry.Frame.chords

OpenCore.lean   35

```lean
def chords := F.B.children.map F.chord
```

**Mathematics**  Give each child a chord.

**Reading Lean**  Map produces one extra edge per child.

[D231](#D231)  [D234](#D234)  [D380](#D380)  [D542](#D542)

<a id="D388"></a>
### D388   Geometry.loom

WireNames.lean   41

```lean
def loom := word (Slots.input M z) (Slots.commands M z) ((board M z).pos 0) (frame M z).last
```

**Mathematics**  Place the command word on the parent ring.

**Reading Lean**  Its endpoints depend on the first input and frame geometry.

[D045](#D045)  [D073](#D073)  [D080](#D080)  [D115](#D115)  [D117](#D117)  [D169](#D169)  [D252](#D252)  [D383](#D383)  [D543](#D543)

<a id="D389"></a>
### D389   Geometry.piece

WireNames.lean   47

```lean
def piece (i : ℕ) := rename (rowName M z i) (chain M z i).ring.body
```

**Mathematics**  Insert the body wiring of one local ring.

**Reading Lean**  Renaming places its coordinates in the shared graph.

[D045](#D045)  [D073](#D073)  [D248](#D248)  [D256](#D256)  [D307](#D307)  [D355](#D355)  [D544](#D544)  [D545](#D545)

<a id="D390"></a>
### D390   Hub.Board.write

HubMarks.lean   18–20

```lean
def write (a : ℕ) (t : Marks) : Code :=
  (Paired.port a, (B.positions.filter (fun d => t.bit d.1 d.2)).map B.edge ++
                  (B.rings.filter t.link).map B.link)
```

**Mathematics**  Write a code by collecting marked position edges and ring links.

**Reading Lean**  Filtering turns the local decisions into an explicit list.

[D087](#D087)  [D238](#D238)  [D378](#D378)  [D519](#D519)  [D523](#D523)  [D533](#D533)  [D540](#D540)  [D541](#D541)  [D546](#D546)  [D547](#D547)

<a id="D391"></a>
### D391   Hub.Move.marks

HubPhases.lean   34–35

```lean
def marks (d : Move) (b : ℕ → Bool) : Marks :=
  ⟨fun i => bits (d.atRing i) (b i),fun i => decide (d.atRing i ≠ 0)⟩
```

**Mathematics**  Translate the move and phases to edge marks.

**Reading Lean**  The two functions decide position edges and links separately.

[D113](#D113)  [D519](#D519)  [D548](#D548)  [D549](#D549)

<a id="D392"></a>
### D392   Hub.Board.loc

HubBoard.lean   18

```lean
loc : ℕ → ℕ → ℕ
```

**Mathematics**  Read the location assigned to ring and slot.

**Reading Lean**  This number precedes conversion to an even label.

[D238](#D238)

<a id="D393"></a>
### D393   Geometry.index

MarkerIndex.lean   58

```lean
def index (i : ℕ) := (tags (script M z)).idxOf (i+1)
```

**Mathematics**  Find the command row labeled by a tape cell.

**Reading Lean**  Adding one to the cell index reserves tag zero for ordinary rows.

[D045](#D045)  [D073](#D073)  [D171](#D171)  [D550](#D550)

<a id="D394"></a>
### D394   Hub.Window

LeafExterior.lean   11–14

```lean
structure Window where
  width : ℕ
  port : ℕ → ℕ
  allows : Color ℕ → Prop
```

**Mathematics**  Model the rest of a ring by a finite window of pins with allowed colorings.

**Reading Lean**  A function locates each terminal. A predicate specifies admissibility.

[D241](#D241)

<a id="D395"></a>
### D395   Hub.Window.allows

LeafExterior.lean   14

```lean
allows : Color ℕ → Prop
```

**Mathematics**  Decide mathematically which window colorings are admissible.

**Reading Lean**  This is a proposition, so it carries no algorithmic requirement.

[D241](#D241)  [D394](#D394)

<a id="D396"></a>
### D396   Geometry.Palette

SocketColors.lean   8

```lean
abbrev Palette := ℕ → Color ℕ
```

**Mathematics**  Assign each ring its own coloring of the pins.

**Reading Lean**  Two arguments select a ring and a pin.

[D241](#D241)

<a id="D397"></a>
### D397   Geometry.program

RootPorts.lean   10–12

```lean
def program (M : Networks) (z : Known) (f g : Color ℕ) :=
  Fixed 0 (Pairing.target (Slots.commands M z)) (stateAt (Slots.input M z) (Slots.commands M z))
    (L M z) f g
```

**Mathematics**  Impose the fixed command constraints on data and parent colors.

**Reading Lean**  The target and successive states come from the same command list.

[D045](#D045)  [D073](#D073)  [D080](#D080)  [D139](#D139)  [D169](#D169)  [D175](#D175)  [D177](#D177)  [D241](#D241)  [D551](#D551)

<a id="D398"></a>
### D398   Geometry.Punctured

ActivePath.lean   9–10

```lean
def Punctured (m i : ℕ) (g : Color ℕ) :=
  ∃ k < m, i = 2*k+1 ∧ g (2*k) = g (2*k+2) ∧ Rest m k g
```

**Mathematics**  Allow one puncture at an odd parent position.

**Reading Lean**  The neighboring even positions agree and Rest enforces the untouched pairs.

[D241](#D241)  [D552](#D552)

<a id="D399"></a>
### D399   Geometry.Bridges

Bridges.lean   12–13

```lean
def Bridges (D : Pairing.Wiring) (f g : Color ℕ) (p : Palette) :=
  ∀ t, (frame M z).Access t f g p → Respects D t
```

**Mathematics**  Require every coloring implementing the given data to respect the bridges.

**Reading Lean**  Access translates between physical labels and local color functions.

[D045](#D045)  [D073](#D073)  [D115](#D115)  [D240](#D240)  [D241](#D241)  [D243](#D243)  [D396](#D396)  [D553](#D553)

<a id="D400"></a>
### D400   Geometry.signals

RingColors.lean   100–101

```lean
def signals (i : ℕ) (b : Bool) := ChordCore.target (!b) ++
  ReadChain.signals (extra M z (child M z i)) (!b)
```

**Mathematics**  Combine the basic chord response with all further read signals.

**Reading Lean**  The same inverted flag supplies the whole chain.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D240](#D240)  [D408](#D408)  [D409](#D409)  [D554](#D554)  [D555](#D555)

<a id="D401"></a>
### D401   Geometry.feed

Shrink.lean   10

```lean
def feed (b : Bool) (p : Color ℕ) (k : ℕ) := if k = 0 then b else p k
```

**Mathematics**  Use the parent value at pin zero and the palette elsewhere.

**Reading Lean**  The conditional specifies the distinguished contact.

[D241](#D241)

<a id="D402"></a>
### D402   Hub.Window.port

LeafExterior.lean   13

```lean
port : ℕ → ℕ
```

**Mathematics**  Map a local pin into the exterior window.

**Reading Lean**  The readiness proof bounds these indices.

[D394](#D394)

<a id="D403"></a>
### D403   Hub.positive

Scheme.lean   12

```lean
def positive (n : ℕ) := (List.range n).tail
```

**Mathematics**  List strictly positive indices less than n.

**Reading Lean**  Tail removes zero when present.



<a id="D404"></a>
### D404   Hub.ChordRing.r

LeafRing.lean   13

```lean
r : ℕ
```

**Mathematics**  Read the terminal count of a chorded ring.

**Reading Lean**  Those terminals occupy its initial range of labels.

[D517](#D517)

<a id="D405"></a>
### D405   Hub.Window.width

LeafExterior.lean   12

```lean
width : ℕ
```

**Mathematics**  Read the number of exterior positions.

**Reading Lean**  Window colorings are inspected only on this range.

[D394](#D394)

<a id="D406"></a>
### D406   Hub.SmallChain

EightChain.lean   93–98

```lean
structure SmallChain where
  ring : ChordRing
  response : ResponseSpec ring
  exterior : Bool → Bool → Bool → Window
  ready : ∀ a t x, (exterior a t x).Ready ring.r
  cuts : ∀ a t x, (exterior a t x).Cuts ring
```

**Mathematics**  Package a ring with its passive response and active obstruction.

**Reading Lean**  The response handles intact storage while the exterior windows certify cuts.

[D394](#D394)  [D404](#D404)  [D517](#D517)  [D556](#D556)  [D557](#D557)  [D558](#D558)

<a id="D407"></a>
### D407   Hub.CompactChain.build

CompactChain.lean   17–19

```lean
def build : ℕ → SmallChain
  | 0 => start
  | k+1 => (build k).push
```

**Mathematics**  Start with the compact ring and add one cell per extra read.

**Reading Lean**  Structural recursion builds the full chain.

[D406](#D406)  [D671](#D671)  [D672](#D672)

<a id="D408"></a>
### D408   Geometry.extra

ReadInventory.lean   17

```lean
def extra (i : ℕ) := occurrences M z i - 1
```

**Mathematics**  Count occurrences beyond the first.

**Reading Lean**  Subtraction on naturals gives zero when there are no extra reads.

[D045](#D045)  [D073](#D073)  [D559](#D559)

<a id="D409"></a>
### D409   Geometry.child

Dimensions.lean   16

```lean
def child (a : ℕ) := (markers M z).idxOf a + 1
```

**Mathematics**  Recover the tape cell from a marker.

**Reading Lean**  The marker list is indexed from zero and cells here start at one.

[D045](#D045)  [D073](#D073)  [D125](#D125)

<a id="D410"></a>
### D410   Geometry.dataSide

Patch.lean   41

```lean
def dataSide := dataPin (borrow M z)
```

**Mathematics**  Route data pins through the distinguished shared marker.

**Reading Lean**  Partial application fixes which marker supplies borrowed pins.

[D045](#D045)  [D073](#D073)  [D560](#D560)  [D561](#D561)

<a id="D411"></a>
### D411   Geometry.spacers

Patch.lean   43

```lean
def spacers := [(1,2),(Slots.span M z-1,0)] ++ (keys M z).map (pad M z)
```

**Mathematics**  Add the two boundary spacers and one per block key.

**Reading Lean**  These pairs fill the specified unused positions.

[D045](#D045)  [D073](#D073)  [D168](#D168)  [D562](#D562)  [D563](#D563)

<a id="D412"></a>
### D412   Geometry.Read

ReadOrder.lean   9

```lean
abbrev Read := ℕ × Lit
```

**Mathematics**  A read records an offset and a literal.

**Reading Lean**  The literal supplies its cell and polarity.

[D419](#D419)

<a id="D413"></a>
### D413   Geometry.fixedData

Patch.lean   37

```lean
def fixedData (s : Read) := signal s.1 s.2.2
```

**Mathematics**  Emit a constant signal at the given offset.

**Reading Lean**  The literal's Boolean component determines the signal.

[D240](#D240)  [D412](#D412)  [D419](#D419)  [D564](#D564)

<a id="D414"></a>
### D414   Geometry.channel

ReadOrder.lean   20

```lean
def channel (i : ℕ) := select (allReads M z) i
```

**Mathematics**  Group reads using a given cell.

**Reading Lean**  Selection keeps the original order.

[D045](#D045)  [D073](#D073)  [D412](#D412)  [D565](#D565)  [D566](#D566)

<a id="D415"></a>
### D415   Geometry.lead

Patch.lean   46

```lean
def lead (i : ℕ) := ((board M z).pos 0 (mark M z i),terminal (mark M z i) 1)
```

**Mathematics**  Connect the parent marker to terminal one of the child.

**Reading Lean**  The two coordinate systems meet in this lead wire.

[D045](#D045)  [D073](#D073)  [D117](#D117)  [D252](#D252)  [D253](#D253)  [D567](#D567)

<a id="D416"></a>
### D416   Geometry.ties

Patch.lean   47–48

```lean
def ties (i : ℕ) :=
  tie (borrow M z) (mark M z i) (offset M z i) (decide (i = y M z)) (fixedBit M z i)
```

**Mathematics**  Install the primary connections for one tape cell.

**Reading Lean**  The tie construction distinguishes the shared cell and supplies the fixed control bit.

[D045](#D045)  [D073](#D073)  [D240](#D240)  [D253](#D253)  [D505](#D505)  [D561](#D561)  [D568](#D568)  [D569](#D569)  [D570](#D570)

<a id="D417"></a>
### D417   Geometry.extensions

Patch.lean   49–50

```lean
def extensions (i : ℕ) :=
  more (borrow M z) (mark M z i) (offset M z i) (others M z i)
```

**Mathematics**  Install connections for all additional reads.

**Reading Lean**  The cable list depends on the other uses of this same cell.

[D045](#D045)  [D073](#D073)  [D253](#D253)  [D561](#D561)  [D569](#D569)  [D571](#D571)  [D572](#D572)

<a id="D418"></a>
### D418   certificate

HubVerifier.lean   65–66

```lean
def certificate (V p : List ℕ) :=
  unaryBlocks V.length (V.length ^ 2) fun a => V.idxOf (p.getD a 0)
```

**Mathematics**  Represent a tour by a square array of bits in unary blocks.

**Reading Lean**  Each row encodes the position of a label in the original vertex list. Rows beyond the tour do not affect decoding.

[F26](#F26)

<a id="D419"></a>
### D419   Pairing.Block.Lit

Block.lean   11

```lean
abbrev Lit := ℕ × Bool
```

**Mathematics**  A literal contains an address and a sign.

**Reading Lean**  The sign is true precisely for a complemented read.



<a id="D420"></a>
### D420   Steps.inputs

ShortSteps.lean   17

```lean
def inputs (b : Sel) := [b.2.1,b.2.2.1,b.1,b.2.2.2]
```

**Mathematics**  Arrange four literals in physical read order.

**Reading Lean**  The permutation puts the second and third arguments before the first and fourth.

[D310](#D310)  [D419](#D419)

<a id="D421"></a>
### D421   Visits.blocks

ShortLength.lean   90–92

```lean
def blocks : List Sel :=
  [chooseY M z,beginX M z,check M z,finishC M z,veto M z] ++
  (F M z ++ G M z).map wr ++ (names (F M z ++ G M z)).map zr
```

**Mathematics**  The selector list has the same order as the node table.

**Reading Lean**  Dropping the identifiers exposes the sequence used for lookup and data assembly.

[D045](#D045)  [D073](#D073)  [D299](#D299)  [D304](#D304)  [D310](#D310)  [D438](#D438)  [D439](#D439)  [D440](#D440)  [D441](#D441)  [D442](#D442)  [D443](#D443)  [D454](#D454)  [D455](#D455)  [D573](#D573)

## Dependency depth 4

<a id="D422"></a>
### D422   Pairing.Net.Data

Net.lean   11

```lean
abbrev Data := List Gate × List Lit
```

**Mathematics**  A network description contains gates followed by output literals.

**Reading Lean**  Outputs can refer directly to inputs, constants or computed gates.

[D419](#D419)  [D443](#D443)

<a id="D423"></a>
### D423   Pairing.Net.encData

Net.lean   15

```lean
abbrev encData := encProd encGates encLits
```

**Mathematics**  Encode a network by encoding both lists.

**Reading Lean**  The product construction keeps the two components recoverable.

[D574](#D574)  [D575](#D575)

<a id="D424"></a>
### D424   Pairing.Net.Realizes

Net.lean   31–40

```lean
structure Realizes (n k : ℕ) (F : List Bool → List Bool) (D : ℕ → Data)
    (extend : List Bool → List Bool) : Prop where
  length : ∀ u, u.length = n → (extend u).length = k
  targets : ∀ o, names (D o).1 = window (o+n) k
  ordered : ∀ o, Ordered (fun x => x ∈ 0 :: window o n) (D o).1
  bounded : ∀ o, ∀ l ∈ (D o).2, l.1 ∈ 0 :: window o (n+k)
  exact : ∀ o (v : Setting), v 0 = false →
    (Holds v (D o).1 ↔ bits v (o+n) k = extend (bits v o n))
  output : ∀ o (v : Setting), v 0 = false → Holds v (D o).1 →
    (D o).2.map (read v) = F (bits v o n)
```

**Mathematics**  The extension is exactly the gate assignment and gives the specified outputs.

**Reading Lean**  Length and addresses come first, followed by order and bounds. The iff in exact gives uniqueness. The final clause checks what is read at the ports.

[D076](#D076)  [D085](#D085)  [D184](#D184)  [D419](#D419)  [D422](#D422)  [D443](#D443)  [D509](#D509)  [D573](#D573)  [D576](#D576)  [D577](#D577)

<a id="D425"></a>
### D425   flagD

ShortUniform.lean   25

```lean
def flagD (a : Input) (s : Name) := leaf a (getL a s)
```

**Mathematics**  D indicates a leaf on the left.

**Reading Lean**  The record must be checked separately before relying on this bit.

[D046](#D046)  [D082](#D082)  [D318](#D318)  [D491](#D491)

<a id="D426"></a>
### D426   outL

ShortUniform.lean   28

```lean
def outL (a : Input) (s : Name) (x y : Bool) := fit a (joint (readL a (getL a s) x y))
```

**Mathematics**  Compute the candidate dart name for a selected code.

**Reading Lean**  readL chooses an object. Concatenation followed by fit gives the promised field width.

[D046](#D046)  [D082](#D082)  [D318](#D318)  [D578](#D578)  [D579](#D579)  [D580](#D580)

<a id="D427"></a>
### D427   checkR

ShortRecords.lean   37–39

```lean
def checkR (a : Input) (t : Name) : Bool :=
  let r := getR a t
  validR a r && (t == formR a (actual a r) r)
```

**Mathematics**  Validate a dart and require its canonical record with the actual color.

**Reading Lean**  This rejects incorrect colors and stray nonzero fields together.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [D581](#D581)  [D582](#D582)  [D583](#D583)  [D584](#D584)

<a id="D428"></a>
### D428   outR

ShortUniform.lean   29

```lean
def outR (a : Input) (t : Name) (c : Bool) := fit a (joint (readR (getR a t) c).2)
```

**Mathematics**  Compute the requested left name from a dart.

**Reading Lean**  The second projection discards the already known left color.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [D578](#D578)  [D579](#D579)  [D581](#D581)  [D585](#D585)

<a id="D429"></a>
### D429   Double.splice

DoubleTour.lean   37

```lean
def splice (p : List ℕ) := p.map (tag false) ++ p.reverse.map (tag true)
```

**Mathematics**  Traverse the supplied path on one side and its reverse on the other.

**Reading Lean**  Concatenating the tagged lists places the new cross edges at the join and closure.

[D227](#D227)

<a id="D430"></a>
### D430   Double.Marked.project

DoubleTour.lean   103–104

```lean
def project (i : Bool) (q : List ℕ) := (q.filter (keep i)).map base
```

**Mathematics**  Project a list onto one side and remove its tags.

**Reading Lean**  Filtering preserves the relative order of retained vertices.

[D214](#D214)  [D586](#D586)  [D587](#D587)

<a id="D431"></a>
### D431   Double.Marked.select

DoubleTour.lean   158–159

```lean
def select (p q : List ℕ) : Bool :=
  decide (tourEdges (project false q) = tourEdges p)
```

**Mathematics**  Choose the second side exactly when the first recovers the given cycle.

**Reading Lean**  Comparing unordered edge sets makes this independent of orientation.

[D055](#D055)  [D214](#D214)  [D430](#D430)

<a id="D432"></a>
### D432   Hub.tourGraph

HubState.lean   67

```lean
def tourGraph (p : List ℕ) : Graph := ⟨[],p.zip (p.drop 1 ++ p.take 1)⟩
```

**Mathematics**  Form a graph with the cyclic pairs of a list as edge records.

**Reading Lean**  Only adjacency is needed, so the stored vertex list may be empty.

[F03](#F03)

<a id="D433"></a>
### D433   SmithReduction.tag

RawStatement.lean   56–62

```lean
def tag : Op → ℕ
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4
```

**Mathematics**  Give each gate operation a distinct numeric tag.

**Reading Lean**  Pattern matching covers both constants and the logical operations.



<a id="D434"></a>
### D434   SmithReduction.proposal

RawStatement.lean   94–98

```lean
def proposal (n : ℕ) (c : Code) (u : List Bool) : List Bool :=
  let values := c.1.foldl step u
  let w := c.2.map fun o => values.getD o false
  w.take n ++ List.replicate (n - w.length) false
```

**Mathematics**  Evaluate a circuit and adjust its proposed word to the input width.

**Reading Lean**  A fold computes values. Output indices select bits with a false default.

[D153](#D153)  [D588](#D588)

<a id="D435"></a>
### D435   Rotate.test

PathLeaf.lean   9–12

```lean
def test (x : Instance) (a : Port) :=
  Graph.enumeratesBool (G x).vertices a.1 &&
  decide (3 ≤ a.1.length) && decide (a.1.take 2 = (Q x).take 2) &&
  Graph.chainBool (G x).adjBool a.1 && decide (a.2 ∈ pivots x a.1)
```

**Mathematics**  Check legality of a proposed port by executable tests.

**Reading Lean**  The conjunction tests the path and its pivot before using them as a neighbor.

[D034](#D034)  [D071](#D071)  [D133](#D133)  [D137](#D137)  [D138](#D138)  [F04](#F04)  [F05](#F05)  [F10](#F10)  [F14](#F14)

<a id="D436"></a>
### D436   formL

ShortRecords.lean   15–16

```lean
def formL (a : Input) (l : Point) : Name :=
  l.1 :: (mask a (!l.1) (joint l.2) ++ mask a l.1 (joint l.2))
```

**Mathematics**  A left record has one header and two complementary masked fields.

**Reading Lean**  Only the field indexed by the header can carry the name.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D488](#D488)  [D579](#D579)  [D589](#D589)

<a id="D437"></a>
### D437   vertex

ShortIncidence.lean   223

```lean
def vertex (u : Name) : Point := (false,u,u)
```

**Mathematics**  Encode vertex u by the left color zero and the pair (u,u).

**Reading Lean**  The repeated word gives vertices the same field width as edges.

[D082](#D082)  [D484](#D484)  [D488](#D488)

<a id="D438"></a>
### D438   Steps.chooseY

ShortSteps.lean   159

```lean
def chooseY : Sel := ((A M z,false),(T M z,false),(x M z,false),(y M z,false))
```

**Mathematics**  The Y block takes A, T, x and y.

**Reading Lean**  All signs are positive. Its center switches from the shared predicate to the two-option test.

[D045](#D045)  [D073](#D073)  [D150](#D150)  [D310](#D310)  [D419](#D419)  [D503](#D503)  [D505](#D505)  [D590](#D590)

<a id="D439"></a>
### D439   Steps.beginX

ShortSteps.lean   158

```lean
def beginX : Sel := (cold,(A M z,false),(y M z,false),(x M z,false))
```

**Mathematics**  X uses zero, A, y and x.

**Reading Lean**  This makes its new test coincide with the old test of Y. Its first physical read carries A.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D419](#D419)  [D503](#D503)  [D505](#D505)  [D590](#D590)  [D591](#D591)

<a id="D440"></a>
### D440   Steps.check

ShortSteps.lean   162

```lean
def check : Sel := (hot,hot,cold,LV M z)
```

**Mathematics**  The left check tests the validity output.

**Reading Lean**  These constant arguments make the new state equal to the final input.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D419](#D419)  [D591](#D591)  [D592](#D592)  [D593](#D593)

<a id="D441"></a>
### D441   Steps.finishC

ShortSteps.lean   161

```lean
def finishC : Sel := (cold,RV M z,cold,(1,false))
```

**Mathematics**  C ends with a choice of the left color.

**Reading Lean**  The validity bit comes from the right network and the fourth literal targets address one.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D419](#D419)  [D591](#D591)  [D594](#D594)

<a id="D442"></a>
### D442   Steps.veto

ShortSteps.lean   160

```lean
def veto : Sel := (hot,D M z,(x M z,true),cold)
```

**Mathematics**  V vetoes the dummy option on leaves.

**Reading Lean**  The third argument is complemented x. The selector change consequently depends on D times x.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D419](#D419)  [D503](#D503)  [D591](#D591)  [D592](#D592)  [D595](#D595)

<a id="D443"></a>
### D443   Pairing.Net.Gate

Net.lean   10

```lean
abbrev Gate := ℕ × Lit × Lit
```

**Mathematics**  A gate specifies a destination and two signed inputs.

**Reading Lean**  The semantic operation is always conjunction. Signs allow negations.

[D419](#D419)

<a id="D444"></a>
### D444   Slots.writer

ShortSlots.lean   18

```lean
def writer (g : Gate) : Node := (mainKey g.1,wr g)
```

**Mathematics**  A writer node stores the gate test at its stable key.

**Reading Lean**  The first projection of a gate supplies its target address.

[D291](#D291)  [D310](#D310)  [D419](#D419)  [D443](#D443)  [D454](#D454)  [D596](#D596)

<a id="D445"></a>
### D445   Slots.blanker

ShortSlots.lean   19

```lean
def blanker (g : Gate) : Node := (zeroKey g.1,zr g.1)
```

**Mathematics**  A blanker is the zero test for that same address.

**Reading Lean**  It has a separate key so both constraints can be present during a handoff.

[D291](#D291)  [D310](#D310)  [D419](#D419)  [D443](#D443)  [D455](#D455)  [D597](#D597)

<a id="D446"></a>
### D446   Slots.Modes

ShortStart.lean   10

```lean
abbrev Modes := ℕ → Option Bool
```

**Mathematics**  A mode assigns idle, old or new to each key.

**Reading Lean**  Option Bool has exactly the three states required.



<a id="D447"></a>
### D447   Slots.pool

ShortGlue.lean   33–34

```lean
def pool (M : Networks) (z : Known) (f : ℕ → Wiring) :=
  ((table M z).map Prod.fst).flatMap f
```

**Mathematics**  Concatenate one contribution per key in table order.

**Reading Lean**  Each key is passed to the supplied list-valued function.

[D045](#D045)  [D073](#D073)  [D079](#D079)  [D240](#D240)  [D292](#D292)  [D310](#D310)

<a id="D448"></a>
### D448   Slots.piece

ShortStart.lean   13

```lean
def piece (i : ℕ) := rename (localName (left M z i)) (stored M z m i)
```

**Mathematics**  Place the stored program at the physical block.

**Reading Lean**  Relabel its pivot at the left boundary after moving the other contacts.

[D045](#D045)  [D073](#D073)  [D248](#D248)  [D307](#D307)  [D446](#D446)  [D474](#D474)  [D598](#D598)  [D599](#D599)

<a id="D449"></a>
### D449   Slots.modesOf

ShortGlobal.lean   22–23

```lean
def modesOf (A : List Cell) (i : ℕ) :=
  (A.map Prod.snd).getD ((keys A).idxOf i) none
```

**Mathematics**  Look up a mode by the position of its key.

**Reading Lean**  A missing key defaults to idle. The proofs of allocation control actual accesses.

[D291](#D291)  [D600](#D600)  [D601](#D601)

<a id="D450"></a>
### D450   Slots.initList

ShortGlobal.lean   15–19

```lean
def initList : List Cell :=
  [(X M z,pre),(Y M z,off),(V M z,off),(L M z,on),(C M z,off)] ++
  cells writer off (F M z) ++ cells blanker on (F M z) ++
  cells writer off (G0 M z) ++ cells blanker off (G0 M z) ++
  cells writer on (LG M z) ++ cells blanker off (LG M z)
```

**Mathematics**  The initial constraints arm X, the left tests and the forward zero tests.

**Reading Lean**  Follow the state on each group of writers and blankers. Initial order here need not be the spatial order.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D299](#D299)  [D444](#D444)  [D445](#D445)  [D464](#D464)  [D465](#D465)  [D600](#D600)  [D602](#D602)  [D603](#D603)  [D604](#D604)  [D605](#D605)  [D606](#D606)  [D607](#D607)  [D608](#D608)  [D609](#D609)  [D610](#D610)

<a id="D451"></a>
### D451   Steps.Armed

ShortSteps.lean   14

```lean
abbrev Armed := Sel × Bool
```

**Mathematics**  An armed selector specifies its old or new side.

**Reading Lean**  A Boolean is sufficient once the block is known to be active.

[D310](#D310)

<a id="D452"></a>
### D452   Visits.enter

ShortVisits.lean   15

```lean
def enter (b : Armed) := Action.route b true
```

**Mathematics**  Enter the specified armed state from idle.

**Reading Lean**  The last true indicates travel direction, independent of which endpoint is selected.

[D295](#D295)  [D451](#D451)

<a id="D453"></a>
### D453   Visits.leave

ShortVisits.lean   16

```lean
def leave (b : Armed) := Action.route b false
```

**Mathematics**  Leave an armed state for idle.

**Reading Lean**  The direction flag is false. The selected endpoint is unchanged.

[D295](#D295)  [D451](#D451)

<a id="D454"></a>
### D454   Steps.wr

ShortSteps.lean   105

```lean
def wr (g : Gate) : Sel := (hot,g.2.1,neg g.2.2,(g.1,false))
```

**Mathematics**  The write block tests a gate equation in its new state.

**Reading Lean**  The negation on the second literal cancels the complement inside the product gate.

[D310](#D310)  [D419](#D419)  [D443](#D443)  [D592](#D592)  [D613](#D613)

<a id="D455"></a>
### D455   Steps.zr

ShortSteps.lean   106

```lean
def zr (i : ℕ) : Sel := (hot,hot,hot,(i,false))
```

**Mathematics**  The blanker tests that address i is zero.

**Reading Lean**  Three true constants suppress the changing term and leave the negated target.

[D310](#D310)  [D419](#D419)  [D592](#D592)

<a id="D456"></a>
### D456   Tape.F0

ShortTape.lean   32–38

```lean
def F0 : List Gate :=
  let n := width z.val
  let o := T M z + 3
  [thirdGate M z] ++
    field o n o true (la M z) ++
    field (o+n) n (x M z) true (lb M z) ++
    field (o+n+n) n (y M z) true (lc M z)
```

**Mathematics**  The forward record list computes the third indicator and fills three masked fields.

**Reading Lean**  Its offset leaves space for the header. Order of the three sources matches the color codes.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D150](#D150)  [D443](#D443)  [D503](#D503)  [D505](#D505)  [D614](#D614)  [D615](#D615)  [D616](#D616)  [D617](#D617)  [D618](#D618)

<a id="D457"></a>
### D457   Tape.RG

ShortTape.lean   25

```lean
def RG := (DR M z).1
```

**Mathematics**  RG is the list of right lookup gates.

**Reading Lean**  Project the first component of the relocated right description.

[D045](#D045)  [D073](#D073)  [D419](#D419)  [D443](#D443)  [D619](#D619)

<a id="D458"></a>
### D458   Visits.addChecks

ShortSchedule.lean   18

```lean
def addChecks : Guard := (finishC M z,true) :: mains (G0 M z)
```

**Mathematics**  Arm right validity and the reconstruction equations.

**Reading Lean**  Their presence will justify dropping the earlier description of an incidence.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D336](#D336)  [D441](#D441)  [D451](#D451)  [D462](#D462)  [D464](#D464)

<a id="D459"></a>
### D459   Visits.removeChecks

ShortSchedule.lean   16–17

```lean
def removeChecks : Guard :=
  mains (F0 M z) ++ [(chooseY M z,true),(veto M z,true),(check M z,true)]
```

**Mathematics**  Release the forward record equations and earlier tests.

**Reading Lean**  These are redundant only after the replacement checks have been installed.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D336](#D336)  [D438](#D438)  [D440](#D440)  [D442](#D442)  [D451](#D451)  [D456](#D456)  [D462](#D462)

<a id="D460"></a>
### D460   Visits.inv

ShortVisits.lean   18–20

```lean
def inv : Action → Action
  | .route b d => .route b (!d)
  | .center b i d => .center b i (!d)
```

**Mathematics**  Invert the direction of a visit.

**Reading Lean**  Pattern matching preserves the selector and any target. It flips the final direction bit.

[D295](#D295)  [D310](#D310)  [D451](#D451)

<a id="D461"></a>
### D461   Steps.Center.rev

ShortSteps.lean   61

```lean
rev : Bool
```

**Mathematics**  Read the traversal direction of a center.

**Reading Lean**  The visit constructor copies this flag.

[D202](#D202)

<a id="D462"></a>
### D462   Steps.mains

ShortSteps.lean   108

```lean
def mains (L : List Gate) : Guard := L.map (fun g => (wr g,true))
```

**Mathematics**  Replace each gate by its armed equation test.

**Reading Lean**  The true component indicates the new endpoint of the writer.

[D310](#D310)  [D336](#D336)  [D443](#D443)  [D451](#D451)  [D454](#D454)

<a id="D463"></a>
### D463   Steps.zeros

ShortSteps.lean   107

```lean
def zeros (L : List Gate) : Guard := (names L).map (fun i => (zr i,true))
```

**Mathematics**  Replace each gate target by an armed zero test.

**Reading Lean**  Only destination addresses are needed to build these blankers.

[D310](#D310)  [D336](#D336)  [D443](#D443)  [D451](#D451)  [D455](#D455)  [D573](#D573)

<a id="D464"></a>
### D464   Tape.G0

ShortTape.lean   39–41

```lean
def G0 : List Gate :=
  let n := width z.val
  field 1 n 1 false (ra M z) ++ field (1+n) n 1 true (rb M z)
```

**Mathematics**  Rebuild both left name fields under complementary masks.

**Reading Lean**  Address one controls both writes. The two offsets put them next to each other.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D443](#D443)  [D615](#D615)  [D620](#D620)  [D621](#D621)

<a id="D465"></a>
### D465   Tape.LG

ShortTape.lean   24

```lean
def LG := (DL M z).1 ++ stamp M z
```

**Mathematics**  Left gates include the extra two flag writes.

**Reading Lean**  Appending stamp makes these copies actual destinations in the tape partition.

[D045](#D045)  [D073](#D073)  [D419](#D419)  [D443](#D443)  [D622](#D622)  [D623](#D623)

<a id="D466"></a>
### D466   OddPath.Site

OddPath.lean   71

```lean
abbrev Site (V : Type) (m : ℕ) := V ⊕ Fin (2*m+1)
```

**Mathematics**  Sites are program pins together with internal path legs.

**Reading Lean**  The sum type keeps these labels disjoint even when their numeric indices coincide.



<a id="D467"></a>
### D467   OddPath.wires

OddPath.lean   74–76

```lean
def wires (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ) (E : Wires V) :
    Wires (Site V m) :=
  weave p a M (fun j => leg m (j-2)) m Sum.inl ++ rename Sum.inl E
```

**Mathematics**  Combine the cut program with the passive exterior.

**Reading Lean**  Both use the left injection for original pins. Path legs use the other injection.

[D248](#D248)  [D307](#D307)  [D466](#D466)  [D469](#D469)  [D624](#D624)

<a id="D468"></a>
### D468   OddPath.Routed

PathPhysical.lean   14–21

```lean
def Routed (m j : ℕ) (loop : Bool) (b : Bool) (g q : Color ℕ) : Prop :=
  (q 0 = if j = T m ∧ loop then q 0 else q (T m)) ∧
  (b = if j = T m ∧ !loop then q 0 else q (T m)) ∧
  (∀ i ≤ 2*m, g i = if i+1 = j then q 0 else q (i+1)) ∧
  ∀ i < T m, omitEdge j i = false → q i = q (i+1)
```

**Mathematics**  The routed colors agree on the return, redirected leg and kept path edges.

**Reading Lean**  At the last site the two wire choices differ. Elsewhere the leg at the hole is identified with the start.

[D078](#D078)  [D081](#D081)  [D241](#D241)

<a id="D469"></a>
### D469   OddPath.leg

OddPath.lean   72

```lean
def leg (m : ℕ) (i : ℕ) : Site V m := .inr ⟨i%(2*m+1),Nat.mod_lt _ (by omega)⟩
```

**Mathematics**  Embed a leg index into the finite site set.

**Reading Lean**  Modulo gives a total function. The intended indices already lie in range.

[D466](#D466)

<a id="D470"></a>
### D470   Network.Constant

Connectivity.lean   20

```lean
def Constant (f : Color V) := ∀ x y, f x = f y
```

**Mathematics**  A coloring is constant if every pair of sites agrees.

**Reading Lean**  This conclusion excludes any disconnected component that could be colored independently.

[D241](#D241)

<a id="D471"></a>
### D471   Pairing.partner

Pairing.lean   14–16

```lean
def partner (k : ℕ) : Wiring → ℕ
  | [] => k
  | (a,b) :: ws => if k == a then b else if k == b then a else partner k ws
```

**Mathematics**  Return the mate of k in a matching.

**Reading Lean**  The two tests allow either endpoint order. The fallback k applies if no pair is found.

[D079](#D079)  [D240](#D240)

<a id="D472"></a>
### D472   Pairing.removeAt

Pairing.lean   18–19

```lean
def removeAt (k : ℕ) (ws : Wiring) : Wiring :=
  ws.filter fun (a,b) => k != a && k != b
```

**Mathematics**  Delete pairs meeting a specified label.

**Reading Lean**  The conjunction retains only pairs avoiding that label at both ends.

[D079](#D079)  [D240](#D240)

<a id="D473"></a>
### D473   SelectorBlock.Interval.far

SelectorInterval.lean   17

```lean
def far (p m i : ℕ) := if i = 0 then p+m else p+i
```

**Mathematics**  Translate a local data contact to a global label.

**Reading Lean**  Local zero connects at the far end. Other labels use their offset.



<a id="D474"></a>
### D474   Slots.left

ShortSlots.lean   152

```lean
def left (i : ℕ) := 2 + 26 * addr M z i
```

**Mathematics**  Each block begins two positions past a multiple of 26.

**Reading Lean**  Use the table index rather than the persistent key.

[D045](#D045)  [D073](#D073)  [D625](#D625)

<a id="D475"></a>
### D475   Slots.localData

ShortLine.lean   17–19

```lean
def localData (v : Setting) (b : Sel) :=
  Fast.data (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1)
    (Block.read v b.2.2.2)
```

**Mathematics**  Evaluate four signed inputs before building the data matching.

**Reading Lean**  The tuple projections supply a,t,x,y. Fast.data then orders the physical groups.

[D076](#D076)  [D240](#D240)  [D310](#D310)  [D419](#D419)  [D509](#D509)  [D626](#D626)

<a id="D476"></a>
### D476   Slots.resolve

ShortLine.lean   14–15

```lean
def resolve (i : ℕ) : Sel :=
  (blocks M z).getD (addr M z i) (beginX M z)
```

**Mathematics**  Look up the selector at a node address.

**Reading Lean**  The default X ensures totality. The address lemma establishes the intended lookup for actual jobs.

[D045](#D045)  [D073](#D073)  [D310](#D310)  [D421](#D421)  [D439](#D439)  [D625](#D625)

<a id="D477"></a>
### D477   Pairing.Schedule.resolve

HubSchedule.lean   31–32

```lean
def resolve (W : Wiring) (op : Op) : Wire :=
  (if op.1.1 then partner op.2.1 W else op.2.1, if op.1.2 then partner op.2.2 W else op.2.2)
```

**Mathematics**  Resolve each reference against the current matching.

**Reading Lean**  A true flag requests a mate. False leaves the endpoint as written.

[D079](#D079)  [D240](#D240)  [D312](#D312)  [D471](#D471)

<a id="D478"></a>
### D478   Pairing.Schedule.visit

HubVisit.lean   70–71

```lean
def visit (a e : ℕ) (cmds : Wiring) : Script :=
  fromLabel e :: toLabel a :: (cmds.map plain ++ [plain (e,a),fromLabel 1])
```

**Mathematics**  A visit surrounds a local word by two entry and two exit commands.

**Reading Lean**  The two boundary labels control the framing. Its four extra steps enter the cost formula.

[D079](#D079)  [D240](#D240)  [D311](#D311)  [D312](#D312)  [D627](#D627)  [D628](#D628)  [D629](#D629)

<a id="D479"></a>
### D479   SelectorBlock.Interval.shift

SelectorInterval.lean   16

```lean
def shift (p i : ℕ) := if i = 0 then 0 else p+i
```

**Mathematics**  Shift positive contacts and keep the global pivot at zero.

**Reading Lean**  This convention is used while visiting a block.



<a id="D480"></a>
### D480   Visits.localWord

ShortLength.lean   12–15

```lean
def localWord : Action → Wiring
  | .route b d => if d then route Fast.routes b.2 else retreat Fast.routes b.2
  | .center _ _ d => [link Fast.routes d]
```

**Mathematics**  A route uses an outward or return word. A center uses one link.

**Reading Lean**  The action constructor selects between those cases and the Boolean chooses direction.

[D079](#D079)  [D240](#D240)  [D295](#D295)  [D310](#D310)  [D451](#D451)  [D630](#D630)  [D631](#D631)  [D632](#D632)  [D633](#D633)

<a id="D481"></a>
### D481   Slots.Job

ShortSlots.lean   14

```lean
abbrev Job := ℕ × Action
```

**Mathematics**  An addressed job combines a key and an action.

**Reading Lean**  The key survives schedule reversal.

[D295](#D295)

<a id="D482"></a>
### D482   Slots.program

ShortOccupancy.lean   34–36

```lean
def program :=
  pFront M z ++ (F M z).flatMap gateJob ++ pSwitch M z ++
  reverseJobs (turn (C M z) 1 false :: (G M z).flatMap gateJob)
```

**Mathematics**  The physical program assigns persistent keys to every logical visit.

**Reading Lean**  Compare script after erasing the first component. The order of actions agrees.

[D045](#D045)  [D073](#D073)  [D299](#D299)  [D304](#D304)  [D443](#D443)  [D481](#D481)  [D609](#D609)  [D634](#D634)  [D635](#D635)  [D636](#D636)  [D637](#D637)  [D638](#D638)

<a id="D483"></a>
### D483   validL

ShortIncidence.lean   26–29

```lean
def validL (a : Input) (l : Point) : Bool :=
  if l.1 then Book.edge a l.2.1 l.2.2
  else Book.alive a l.2.1 && (l.2.1 == l.2.2)
```

**Mathematics**  Valid left objects are ordered edges or repeated names of nonisolated vertices.

**Reading Lean**  The first Boolean selects the case. The second case requires both equality and a live neighbor.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D488](#D488)  [D639](#D639)  [D640](#D640)

<a id="D484"></a>
### D484   Point

ShortIncidence.lean   11

```lean
abbrev Point := Bool × Obj
```

**Mathematics**  A point records a left color and an object.

**Reading Lean**  The tag distinguishes vertex and edge before serialization.

[D488](#D488)

<a id="D485"></a>
### D485   Dart.allowed

DartColor.lean   28–31

```lean
def allowed (i j : Fin 3) (x y : Bool) : Bool :=
  let a := (i == 1 || j == 1)
  let t := (i == 2 || j == 2)
  (a && !y) ^^ (t && !x)
```

**Mathematics**  Two offer flags select the allowed color codes by exclusive or.

**Reading Lean**  Evaluate on 00, 10, 01 and 11 to get A xor T, A, T and zero. This is the new Y predicate.

[D708](#D708)

<a id="D486"></a>
### D486   opt1

ShortIncidence.lean   43

```lean
def opt1 (a : Input) (l : Point) := tag a (first a l).1 (first a l).2
```

**Mathematics**  The first offer is the color of the first dart.

**Reading Lean**  Both coordinates of the chosen ordered pair go into tag.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D641](#D641)  [D642](#D642)

<a id="D487"></a>
### D487   opt2

ShortIncidence.lean   44–45

```lean
def opt2 (a : Input) (l : Point) :=
  if leaf a l then (1 : Fin 3) else tag a (second a l).1 (second a l).2
```

**Mathematics**  The second offer is color one at a leaf and the second dart color elsewhere.

**Reading Lean**  The leaf branch deliberately fills the otherwise unused slot.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D491](#D491)  [D641](#D641)  [D643](#D643)  [D690](#D690)

<a id="D488"></a>
### D488   Obj

ShortIncidence.lean   10

```lean
abbrev Obj := Name × Name
```

**Mathematics**  An object is a pair of names.

**Reading Lean**  This same type represents an ordered edge, a repeated vertex or an oriented dart.

[D082](#D082)

<a id="D489"></a>
### D489   getC

ShortRecords.lean   23

```lean
def getC (s : Name) := s.getD 0 false
```

**Mathematics**  Read the first bit as the left color.

**Reading Lean**  The false fallback defines behavior on short input. Validation handles such strings.

[D082](#D082)

<a id="D490"></a>
### D490   peel

ShortRecords.lean   22

```lean
def peel (a : Input) (s : Name) : Obj := (s.take a.1,(s.drop a.1).take a.1)
```

**Mathematics**  Split a word into two n-bit names.

**Reading Lean**  The second take limits how much of a longer list is observed.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [F02](#F02)

<a id="D491"></a>
### D491   leaf

ShortIncidence.lean   35

```lean
def leaf (a : Input) (l : Point) := !l.1 && oddAt a l.2.1
```

**Mathematics**  A left leaf is a vertex with odd degree.

**Reading Lean**  The negated tag excludes edge objects before applying the degree test.

[D046](#D046)  [D082](#D082)  [D183](#D183)  [D484](#D484)  [D488](#D488)

<a id="D492"></a>
### D492   Hub.Layout.tie

HubConverse.lean   181–183

```lean
def tie (L : Layout) (a z : ℕ) := if z = a then L.M.v else L.attach z
```

**Mathematics**  Attach the selected port to the marked endpoint in the compressed view.

**Reading Lean**  Every other port retains its own attachment.

[D187](#D187)  [D191](#D191)  [D224](#D224)  [D225](#D225)

<a id="D493"></a>
### D493   Hub.Layout.mate

Hub.lean   23

```lean
mate : ℕ → ℕ
```

**Mathematics**  Read the pairing map on layout ports.

**Reading Lean**  The mate participates in the core connectivity condition.

[D187](#D187)

<a id="D494"></a>
### D494   Pairing.Detached

Splice.lean   31–32

```lean
def Detached (S : List ℕ) (W : Wiring) : Prop :=
  ∃ f, Respects W f ∧ Within S f false ∧ ∃ i ∈ ends W, f i = true
```

**Mathematics**  A component is detached if a respecting coloring vanishes on the boundary but is true somewhere on a wire.

**Reading Lean**  The existential supplies a Boolean witness to separation.

[D240](#D240)  [D241](#D241)  [D243](#D243)  [D245](#D245)  [D247](#D247)

<a id="D495"></a>
### D495   Geometry.Frame.ports

HubExpansion.lean   16

```lean
def ports := F.ends.map port
```

**Mathematics**  Convert the frame ends to port labels.

**Reading Lean**  Map preserves their list order.

[D231](#D231)  [D232](#D232)  [D250](#D250)

<a id="D496"></a>
### D496   Geometry.Frame.decode

HubExpansion.lean   11

```lean
def decode (v : ℕ) := (v-3)/2
```

**Mathematics**  Invert the frame's port numbering.

**Reading Lean**  Subtract the offset and divide by two on valid labels.

[D231](#D231)

<a id="D497"></a>
### D497   Geometry.Frame.one_out

PortSet.lean   17–18

```lean
theorem one_out : 1 ∉ F.B.core.vertices
```

**Mathematics**  Label one is absent from the board core.

**Reading Lean**  This frees the label for the hub.

[D231](#D231)  [D234](#D234)  [D386](#D386)  [F14](#F14)

<a id="D498"></a>
### D498   Geometry.Frame.endpoints

OpenCore.lean   115–119

```lean
theorem endpoints {x y : ℕ} (h : (x,y) ∈ F.core.edges) :
    x ∈ F.core.vertices ∧ y ∈ F.core.vertices
```

**Mathematics**  Every core edge has both endpoints in the core.

**Reading Lean**  Membership of an edge record implies membership of each component.

[D231](#D231)  [D246](#D246)  [F09](#F09)  [F14](#F14)

<a id="D499"></a>
### D499   Geometry.Frame.degree

HubExpansion.lean   21–26

```lean
theorem degree {x : ℕ} (hx : x ∈ F.core.vertices) :
    (neighborhood F.core x).card +
    (F.ports.toFinset.filter (fun z => F.atCore (decode z) = x)).card +
      (if x = 0 then 1 else 0) = 3
```

**Mathematics**  The core degree plus attached ports and the marked incidence totals three.

**Reading Lean**  The last term counts a single extra edge only at zero.

[D231](#D231)  [D236](#D236)  [D246](#D246)  [D326](#D326)  [D495](#D495)  [D496](#D496)  [F14](#F14)

<a id="D500"></a>
### D500   Pairing.compress

SplicePoly.lean   54

```lean
def compress (W D : Wiring) := D.foldl splice W
```

**Mathematics**  Splice all bridges into the wiring.

**Reading Lean**  The left fold contracts them in list order.

[D079](#D079)  [D240](#D240)  [D644](#D644)

<a id="D501"></a>
### D501   Geometry.Frame.PairedEnds.W

Unspliced.lean   48

```lean
W : Pairing.Wiring
```

**Mathematics**  Extract the first wiring of paired ends.

**Reading Lean**  This supplies the pairs to be compressed.

[D231](#D231)  [D240](#D240)  [D332](#D332)

<a id="D502"></a>
### D502   Geometry.Frame.PairedEnds.D

Unspliced.lean   49

```lean
D : Pairing.Wiring
```

**Mathematics**  Extract the bridges of paired ends.

**Reading Lean**  Their endpoints are consumed during compression.

[D231](#D231)  [D240](#D240)  [D332](#D332)

<a id="D503"></a>
### D503   Tape.x

ShortTape.lean   16

```lean
def x := T M z + 1
```

**Mathematics**  x immediately follows T.

**Reading Lean**  This is the first right header bit. It is set on a public tape.

[D045](#D045)  [D073](#D073)  [D150](#D150)

<a id="D504"></a>
### D504   Steps.source

ShortSteps.lean   163

```lean
def source : Guard := (check M z,true) :: mains (LG M z) ++ zeros (F M z)
```

**Mathematics**  The source guard requires left validity, correct left gates and zero forward targets.

**Reading Lean**  The guard prevents a private change from depending on unrelated unconstrained values.

[D045](#D045)  [D073](#D073)  [D299](#D299)  [D310](#D310)  [D336](#D336)  [D440](#D440)  [D462](#D462)  [D463](#D463)  [D465](#D465)

<a id="D505"></a>
### D505   Tape.y

ShortTape.lean   17

```lean
def y := T M z + 2
```

**Mathematics**  y is the second bit after T.

**Reading Lean**  This bit is zero in a public tape and is the target of the Y center.

[D045](#D045)  [D073](#D073)  [D150](#D150)

<a id="D506"></a>
### D506   Steps.flip

ShortSteps.lean   94

```lean
def flip (c : Center) : Center := { c with rev := !c.rev }
```

**Mathematics**  Reverse a center's direction.

**Reading Lean**  Record update preserves all other fields.

[D202](#D202)  [D204](#D204)  [D310](#D310)  [D336](#D336)  [D345](#D345)  [D347](#D347)  [D461](#D461)

<a id="D507"></a>
### D507   Steps.eval

ShortSteps.lean   18–20

```lean
def eval (v : Setting) (b : Sel) (side : Bool) :=
  if side then SelectorBlock.new (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1) (Block.read v b.2.2.2)
  else SelectorBlock.old (Block.read v b.1) (Block.read v b.2.2.2)
```

**Mathematics**  Evaluate either the old or the new selector condition.

**Reading Lean**  The new side uses four reads while the old uses only the outer two.

[D076](#D076)  [D310](#D310)  [D419](#D419)  [D509](#D509)  [D646](#D646)  [D647](#D647)

<a id="D508"></a>
### D508   Fast.judge

Routes.lean   18

```lean
def judge (a t x y : Bool) (w : Wiring) := Passes 26 w (data a t x y)
```

**Mathematics**  Test connectivity of a proposed pairing against the four signals.

**Reading Lean**  Passes uses 26 local labels.

[D240](#D240)  [D626](#D626)  [D648](#D648)

<a id="D509"></a>
### D509   Pairing.Block.read

Block.lean   19

```lean
def read (v : Setting) (l : Lit) := v l.1 ^^ l.2
```

**Mathematics**  A signed read is the bit exclusive-or its sign.

**Reading Lean**  A false sign leaves the bit unchanged.

[D076](#D076)  [D419](#D419)

<a id="D510"></a>
### D510   Fast.left

Routes.lean   26

```lean
def left := before.foldl step start
```

**Mathematics**  Compute the matching before the selected row.

**Reading Lean**  A fold applies the preceding switches to the initial matching.

[D079](#D079)  [D240](#D240)  [D308](#D308)  [D649](#D649)  [D650](#D650)

<a id="D511"></a>
### D511   Geometry.Diagram.W

Interface.lean   92

```lean
W : Pairing.Wiring
```

**Mathematics**  Read the diagram's first wiring.

**Reading Lean**  It is combined with the bridge list in the physical test.

[D045](#D045)  [D073](#D073)  [D209](#D209)  [D240](#D240)

<a id="D512"></a>
### D512   Geometry.Diagram.D

Interface.lean   93

```lean
D : Pairing.Wiring
```

**Mathematics**  Read the diagram's bridge list.

**Reading Lean**  Its ends lie among the ends of the first wiring.

[D045](#D045)  [D073](#D073)  [D209](#D209)  [D240](#D240)

<a id="D513"></a>
### D513   Geometry.Diagram.cover

Interface.lean   94

```lean
cover : Pairing.Layout (frame M z).ends W D
```

**Mathematics**  Certify the boundary of the diagram.

**Reading Lean**  The layout relates both wiring lists to the frame ends.

[D045](#D045)  [D073](#D073)  [D115](#D115)  [D209](#D209)  [D232](#D232)  [D351](#D351)  [D511](#D511)  [D512](#D512)

<a id="D514"></a>
### D514   Hub.Board.decode

HubReport.lean   53–55

```lean
def decode (c : Code) : Report :=
  ((B.positions.filter (fun d => decide (Paired.port (B.point d) = c.1))).getD 0 (0,0),
    B.rings.map (fun i => (B.read c).bit i 0))
```

**Mathematics**  Recover the move coordinates and phase list from a code.

**Reading Lean**  The first component searches positions while the second reads ring information.

[D087](#D087)  [D238](#D238)  [D378](#D378)  [D520](#D520)  [D523](#D523)  [D532](#D532)  [D533](#D533)  [D546](#D546)  [D651](#D651)

<a id="D515"></a>
### D515   Geometry.assignment

Interface.lean   15–16

```lean
def assignment (b : ℕ → Bool) (i : ℕ) :=
  if i = 0 then false else !b (mark M z i)
```

**Mathematics**  Convert ring bits into a tape setting.

**Reading Lean**  Zero is fixed to false. Other cells invert the bit at the corresponding marker.

[D045](#D045)  [D073](#D073)  [D253](#D253)

<a id="D516"></a>
### D516   Geometry.position

Interface.lean   12

```lean
def position (v : Move) := if v.slot = 0 then 0 else v.slot + 1
```

**Mathematics**  Convert a slot into the position of the path hole.

**Reading Lean**  Zero stays special and positive slots advance by one.

[D113](#D113)  [D239](#D239)

<a id="D517"></a>
### D517   Hub.ChordRing

LeafRing.lean   12–19

```lean
structure ChordRing where
  r : ℕ
  many : 0 < r
  n : ℕ
  l : ℕ
  parity : ChordParity.Layout n l (l+6)
  body : Pairing.Wiring
  cover : (ends ((r+l,r+(l+6)) :: body)).Perm (positive r ++ (positive n).map (r+·))
```

**Mathematics**  A chorded ring records terminals, cycle size, chord location and internal wires.

**Reading Lean**  The proof fields constrain parity and coverage.

[D240](#D240)  [D247](#D247)  [D403](#D403)  [D652](#D652)

<a id="D518"></a>
### D518   Hub.ChordRing.n

LeafRing.lean   15

```lean
n : ℕ
```

**Mathematics**  Read the length of the cycle in a chorded ring.

**Reading Lean**  Terminal labels are counted separately.

[D517](#D517)

<a id="D519"></a>
### D519   Hub.Marks

HubMarks.lean   10–12

```lean
structure Marks where
  bit : ℕ → ℕ → Bool
  link : ℕ → Bool
```

**Mathematics**  Record which ring edges and links are marked.

**Reading Lean**  One Boolean function takes coordinates and the other takes just the ring.



<a id="D520"></a>
### D520   Hub.Board.read

HubMarks.lean   22–25

```lean
def read (d : Code) : Marks :=
  let G := Graph.mk [] d.2
  ⟨fun i k => G.adjBool (B.pos i k) (B.pos i (B.next i k)),
   fun i => G.adjBool (B.parent i) (B.pos i 0)⟩
```

**Mathematics**  Read marked edges from the omitted-edge list.

**Reading Lean**  Simple adjacency tests each position and link independently.

[D087](#D087)  [D238](#D238)  [D252](#D252)  [D519](#D519)  [D653](#D653)  [D654](#D654)  [F03](#F03)  [F04](#F04)

<a id="D521"></a>
### D521   Hub.ChordRing.physical

LeafRing.lean   30–32

```lean
def physical (j : ℕ) (c : Bool) (m : ℕ → Bool) : Pairing.Wiring :=
  C.cycle m ++ (if c then [] else [C.chord]) ++
    (if j == 0 then (0,C.r)::C.body else Tape.rename (C.redirect j) C.body)
```

**Mathematics**  Build the surviving physical wiring for a local opening.

**Reading Lean**  The three contributions handle cycle edges, the possible chord and the body redirection.

[D079](#D079)  [D240](#D240)  [D307](#D307)  [D404](#D404)  [D517](#D517)  [D545](#D545)  [D655](#D655)  [D656](#D656)  [D657](#D657)

<a id="D522"></a>
### D522   Geometry.Frame.chordBit

LocalCover.lean   26–27

```lean
def chordBit (F : Frame) (d : Code) (i : ℕ) :=
  (Graph.mk [] d.2).adjBool (F.B.pos i 11) (F.B.pos i 17)
```

**Mathematics**  Test whether the child's chord is omitted.

**Reading Lean**  The code lists omitted edges, so true means absent from the tour.

[D087](#D087)  [D231](#D231)  [D234](#D234)  [D252](#D252)  [F03](#F03)  [F04](#F04)

<a id="D523"></a>
### D523   Hub.Marks.bit

HubMarks.lean   11

```lean
bit : ℕ → ℕ → Bool
```

**Mathematics**  Check a mark at a ring position.

**Reading Lean**  The two arguments are ring and slot.

[D519](#D519)

<a id="D524"></a>
### D524   Geometry.junctions

WireNames.lean   100–101

```lean
def junctions := contacts M z ++ ((markers M z).map ((board M z).pos 0) ++
  (markers M z).flatMap (pinsAt M z))
```

**Mathematics**  Assemble all endpoints needed for bridges.

**Reading Lean**  Contacts, parent markers and ring terminals contribute separately.

[D045](#D045)  [D073](#D073)  [D117](#D117)  [D125](#D125)  [D252](#D252)  [D658](#D658)  [D659](#D659)

<a id="D525"></a>
### D525   Geometry.palette

Shrink.lean   9

```lean
def palette (t : Color ℕ) (i k : ℕ) := t (terminal i k)
```

**Mathematics**  Read a palette from a physical coloring.

**Reading Lean**  The terminal labelling translates the two indices.

[D241](#D241)  [D567](#D567)

<a id="D526"></a>
### D526   Geometry.agrees

Bridges.lean   15–16

```lean
def agrees (b : ℕ → Bool) (g : Color ℕ) (p : Palette) :=
  ∀ i ∈ markers M z, Respects (signals M z i (b i)) (feed (g i) (p i))
```

**Mathematics**  Demand agreement with every ring's simulated signals.

**Reading Lean**  Feed supplies pin zero and the rest of the palette.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D241](#D241)  [D243](#D243)  [D396](#D396)  [D400](#D400)  [D401](#D401)

<a id="D527"></a>
### D527   Geometry.Data

Bridges.lean   9

```lean
def Data (b : ℕ → Bool) := Slots.data M z (assignment M z b)
```

**Mathematics**  Compute the data matching for a setting of the rings.

**Reading Lean**  The assignment translates physical phases back into tape convention.

[D045](#D045)  [D073](#D073)  [D178](#D178)  [D240](#D240)  [D515](#D515)

<a id="D528"></a>
### D528   Geometry.contact

WireNames.lean   11

```lean
def contact (x : ℕ) := 4*x+3
```

**Mathematics**  Number a data contact.

**Reading Lean**  The result is three modulo four, distinguishing this label class.



<a id="D529"></a>
### D529   Geometry.bankPins

Skeleton.lean   22

```lean
def bankPins := (markers M z).flatMap (pinsAt M z)
```

**Mathematics**  List all pins across the marker bank.

**Reading Lean**  FlatMap collects each marker's positive terminals.

[D045](#D045)  [D073](#D073)  [D125](#D125)  [D659](#D659)

<a id="D530"></a>
### D530   Hub.Walk.traverse

HubWalk.lean   36–37

```lean
def traverse (G : Graph) (u v : ℕ) : List ℕ :=
  (step G)^[G.distinctVertices.length - 2] [other G v u,v]
```

**Mathematics**  Trace the selected cycle for a bounded number of steps.

**Reading Lean**  Start with two labels and prepend one at each step until reaching the number of distinct vertices.

[D660](#D660)  [D661](#D661)  [F03](#F03)  [F08](#F08)

<a id="D531"></a>
### D531   Hub.Wiring.selectedGraph

HubState.lean   131–132

```lean
def selectedGraph (d : Code) : Graph :=
  ⟨W.expanded.vertices,W.expanded.edges.filter (fun e => !(W.droppedGraph d).adjBool e.1 e.2)⟩
```

**Mathematics**  Remove dropped edges from the expanded graph.

**Reading Lean**  Filtering leaves the vertex set intact.

[D087](#D087)  [D193](#D193)  [D329](#D329)  [D662](#D662)  [F03](#F03)  [F04](#F04)  [F09](#F09)  [F14](#F14)

<a id="D532"></a>
### D532   Hub.Board.point

HubBoard.lean   42

```lean
def point (d : ℕ × ℕ) := B.pos d.1 d.2
```

**Mathematics**  Convert a coordinate pair to its board vertex.

**Reading Lean**  Projections supply the ring and slot.

[D238](#D238)  [D252](#D252)

<a id="D533"></a>
### D533   Hub.Board.positions

HubBoard.lean   40

```lean
def positions := B.rings.flatMap (fun i => (List.range (B.size i)).map fun k => (i,k))
```

**Mathematics**  List every board coordinate.

**Reading Lean**  Each ring contributes a range of its own length.

[D238](#D238)  [D378](#D378)  [D379](#D379)

<a id="D534"></a>
### D534   Hub.Shape.slots

HubShape.lean   64

```lean
def slots := (0 :: S.children).flatMap (fun i => (List.range (S.size i)).map fun k => (i,k))
```

**Mathematics**  List all coordinates before numbering a shape.

**Reading Lean**  The order is parent first, then children.

[D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D535"></a>
### D535   Hub.Shape.odd

HubShape.lean   54

```lean
odd : ∀ j ∈ children, j % 2 = 1
```

**Mathematics**  Each child occupies an odd index on its parent.

**Reading Lean**  The remainder expresses parity.

[D372](#D372)  [D373](#D373)

<a id="D536"></a>
### D536   Hub.Shape.bound

HubShape.lean   55

```lean
bound : ∀ j ∈ children, j < size 0
```

**Mathematics**  Child labels are within the parent length.

**Reading Lean**  This bounds the attachment coordinates.

[D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D537"></a>
### D537   Hub.Shape.long

HubShape.lean   56

```lean
long : ∀ i ∈ 0 :: children, 6 ≤ size i
```

**Mathematics**  Every ring has at least six positions.

**Reading Lean**  The list includes the parent and all children.

[D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D538"></a>
### D538   Hub.Shape.even

HubShape.lean   57

```lean
even : ∀ i ∈ 0 :: children, size i % 2 = 0
```

**Mathematics**  Every ring has even length.

**Reading Lean**  Alternating phases therefore fit around a ring.

[D372](#D372)  [D373](#D373)  [D374](#D374)

<a id="D539"></a>
### D539   Geometry.Frame.endSlot

OpenCore.lean   31

```lean
def endSlot := F.B.size 0 - 1
```

**Mathematics**  Compute the final parent slot.

**Reading Lean**  The length is one more than the last index.

[D231](#D231)  [D234](#D234)  [D379](#D379)

<a id="D540"></a>
### D540   Hub.Board.edge

HubBoard.lean   44

```lean
def edge (d : ℕ × ℕ) := (B.point d, B.pos d.1 (B.next d.1 d.2))
```

**Mathematics**  Form the edge to the following ring coordinate.

**Reading Lean**  The successor wraps at the end.

[D238](#D238)  [D252](#D252)  [D532](#D532)  [D653](#D653)

<a id="D541"></a>
### D541   Hub.Board.link

HubBoard.lean   46

```lean
def link (i : ℕ) := (B.parent i, B.pos i 0)
```

**Mathematics**  Join a ring's parent site to its slot zero.

**Reading Lean**  The parent function treats ring zero separately.

[D238](#D238)  [D252](#D252)  [D654](#D654)

<a id="D542"></a>
### D542   Geometry.Frame.chord

OpenCore.lean   34

```lean
def chord (i : ℕ) := (F.B.pos i 11,F.B.pos i 17)
```

**Mathematics**  Join positions 11 and 17 of a child.

**Reading Lean**  Their difference of six fixes the chord span.

[D231](#D231)  [D234](#D234)  [D252](#D252)

<a id="D543"></a>
### D543   Geometry.word

WireNames.lean   36–38

```lean
def word (W P : Pairing.Wiring) (q : ℕ → ℕ) (last : ℕ) :=
  (0,1) :: (last,contact 0) ::
  weave 0 (Pairing.target P) (stateAt W P) (fun j => q (j-2)) P.length contact
```

**Mathematics**  Wire the two boundary pairs and the sequence of command steps.

**Reading Lean**  Weave uses the successive states to connect the parent and contacts.

[D079](#D079)  [D175](#D175)  [D177](#D177)  [D240](#D240)  [D528](#D528)  [D624](#D624)

<a id="D544"></a>
### D544   Geometry.rowName

WireNames.lean   43–45

```lean
def rowName (i : ℕ) (u : ℕ) :=
  let C := (chain M z i).ring
  if u < C.r then terminal i u else (board M z).pos i (u-C.r)
```

**Mathematics**  Translate local pin or cycle labels into physical labels.

**Reading Lean**  A comparison with the terminal count separates the two ranges.

[D045](#D045)  [D073](#D073)  [D117](#D117)  [D252](#D252)  [D256](#D256)  [D355](#D355)  [D404](#D404)  [D517](#D517)  [D567](#D567)

<a id="D545"></a>
### D545   Hub.ChordRing.body

LeafRing.lean   18

```lean
body : Pairing.Wiring
```

**Mathematics**  Read the fixed internal wiring of a chorded ring.

**Reading Lean**  Cycle edges and the chord are handled separately.

[D240](#D240)  [D517](#D517)

<a id="D546"></a>
### D546   Hub.Paired.port

HubWiring.lean   70

```lean
def port (x : ℕ) := x + 3
```

**Mathematics**  Offset the paired representation by three.

**Reading Lean**  This helper acts on a position label already supplied by the board.



<a id="D547"></a>
### D547   Hub.Marks.link

HubMarks.lean   12

```lean
link : ℕ → Bool
```

**Mathematics**  Check the mark on a ring link.

**Reading Lean**  One Boolean per ring suffices.

[D519](#D519)

<a id="D548"></a>
### D548   Hub.Move.bits

HubPhases.lean   32

```lean
def bits (j : ℕ) (b : Bool) (k : ℕ) := if j = 0 then Ring.alt b k else Ring.forced j k
```

**Mathematics**  Alternate from the chosen phase or use a pattern forced by the hole.

**Reading Lean**  A zero local index invokes ordinary alternating storage.

[D113](#D113)  [D663](#D663)  [D664](#D664)

<a id="D549"></a>
### D549   Hub.Move.atRing

HubPhases.lean   28–30

```lean
def atRing (d : Move) (i : ℕ) :=
  if i = d.ring then d.slot else if i = 0 then d.ring else 0
```

**Mathematics**  Locate the effect of the move in a given ring.

**Reading Lean**  The active ring sees its slot and the parent sees the child index. Other rings get zero.

[D113](#D113)  [D118](#D118)  [D239](#D239)

<a id="D550"></a>
### D550   Geometry.tags

MarkerIndex.lean   15

```lean
def tags (A : List Action) := (A.map Visits.code).flatMap rowTags
```

**Mathematics**  Extract one tag per row from a script.

**Reading Lean**  Each action expands into a list before concatenation.

[D295](#D295)  [D665](#D665)  [D666](#D666)  [D667](#D667)

<a id="D551"></a>
### D551   Tape.Fixed

Tape.lean   49–52

```lean
def Fixed : ℕ → Color V → Color ℕ → Prop
  | 0, f, g => Respects (M 0) (update f p (g 0))
  | i+1, f, g => f (a i) = g (2*i+2) ∧ Fixed i (update f (a i) (g (2*i+1))) g
```

**Mathematics**  Specify color consistency across successive command positions.

**Reading Lean**  The recursive predicate checks the required pairings with the updated pivot color.

[D241](#D241)  [D243](#D243)  [D248](#D248)

<a id="D552"></a>
### D552   OddPath.Rest

OddPath.lean   123–125

```lean
def Rest (m k : ℕ) (g : Color ℕ) : Prop :=
  (∀ i < k, g (2*i) = g (2*i+1)) ∧
  ∀ i, k < i → i < m → g (2*i+1) = g (2*i+2)
```

**Mathematics**  Enforce the untouched pairs before and after an opening.

**Reading Lean**  The pairing shifts by one across the omitted index.

[D241](#D241)

<a id="D553"></a>
### D553   Geometry.Frame.Access

SocketColors.lean   13–15

```lean
def Frame.Access (F : Frame) (t : Color ℕ) (f g : Color ℕ) (p : Palette) :=
  t ∘ contact = f ∧ (∀ k < F.endSlot, t (F.B.pos 0 k) = g k) ∧
    ∀ i k, t (terminal i k) = p i k
```

**Mathematics**  Relate a physical coloring to the local data, parent and terminal colorings.

**Reading Lean**  The conjuncts specify the allowed coordinate ranges.

[D231](#D231)  [D234](#D234)  [D241](#D241)  [D252](#D252)  [D396](#D396)  [D528](#D528)  [D539](#D539)  [D567](#D567)

<a id="D554"></a>
### D554   ChordCore.target

ChordCore.lean   185–186

```lean
def target (y : Bool) : Wiring :=
  [(0,1),(8,9),(10,11),(12,13)] ++ signal 2 (!y)
```

**Mathematics**  Give the basic chord response for one logical value.

**Reading Lean**  Four fixed pairs accompany the switch signal.

[D240](#D240)  [D564](#D564)

<a id="D555"></a>
### D555   Hub.ReadChain.signals

ReadChain.lean   46

```lean
def signals (n : ℕ) (v : Bool) := (List.range n).flatMap fun j => signal (14+6*j) v
```

**Mathematics**  Add a six-pin signal for each further read.

**Reading Lean**  The first extra group begins at 14.

[D079](#D079)  [D564](#D564)

<a id="D556"></a>
### D556   Hub.ResponseSpec

LeafPassive.lean   10–16

```lean
structure ResponseSpec (C : ChordRing) where
  target : Bool → Pairing.Wiring
  project : Bool → ℕ → ℕ
  bound : ∀ b i, i < C.n → project b i < C.r
  terminal : ∀ b i, i ∈ ends (target b) → i < C.r
  realizes : ∀ b f, Respects (C.physical 0 false (Ring.alt b)) f ↔
    Respects (target b) f ∧ ∀ i < C.n, f (C.r+i) = f (project b i)
```

**Mathematics**  Describe how an intact ring simulates a terminal wiring.

**Reading Lean**  The equivalence also assigns every internal position a terminal color, excluding hidden freedom.

[D240](#D240)  [D241](#D241)  [D243](#D243)  [D247](#D247)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D521](#D521)  [D663](#D663)

<a id="D557"></a>
### D557   Hub.Window.Ready

ReadWindow.lean   11–16

```lean
structure Ready (E : Window) (r : ℕ) : Prop where
  positive : 0 < E.width
  pivot : E.port 0 = 0
  pins : ∀ i < r, E.port i < E.width ∧ (E.port i = 0 → i = 0)
  flat : ∀ a, E.allows (fun _ => a)
  congr : ∀ f g, (∀ i < E.width, f i = g i) → E.allows f → E.allows g
```

**Mathematics**  Certify that a window can be used at the given arity.

**Reading Lean**  Pin zero is special. Allowed colorings include constants and depend only on in-range values.

[D241](#D241)  [D394](#D394)  [D395](#D395)  [D402](#D402)  [D405](#D405)

<a id="D558"></a>
### D558   Hub.Window.Cuts

LeafExterior.lean   23–24

```lean
def Cuts (C : ChordRing) :=
  ∀ j c m, ChordParity.Exit C.n C.l (C.l+6) j c m → ¬ E.Joined C (C.physical j c m)
```

**Mathematics**  Every legal exit makes the combined local wiring disconnected.

**Reading Lean**  Negating Joined expresses the existence of a nonconstant consistent coloring.

[D394](#D394)  [D517](#D517)  [D518](#D518)  [D521](#D521)  [D668](#D668)  [D669](#D669)  [D670](#D670)

<a id="D559"></a>
### D559   Geometry.occurrences

ReadInventory.lean   16

```lean
def occurrences (i : ℕ) := List.count i (reads M z)
```

**Mathematics**  Count a cell's appearances among nonzero reads.

**Reading Lean**  List count distinguishes repetitions.

[D045](#D045)  [D073](#D073)  [D140](#D140)

<a id="D560"></a>
### D560   Geometry.dataPin

Patch.lean   17–19

```lean
def dataPin (Y : ℕ) (k : ℕ) :=
  if k = 30 then terminal Y 8 else if k = 32 then terminal Y 10
    else if k = 34 then terminal Y 12 else contact k
```

**Mathematics**  Divert three distinguished data pins to a shared ring.

**Reading Lean**  The remaining labels follow the ordinary contact convention.

[D528](#D528)  [D567](#D567)

<a id="D561"></a>
### D561   Geometry.borrow

Patch.lean   40

```lean
def borrow := mark M z (y M z)
```

**Mathematics**  Identify the marker supplying the shared value.

**Reading Lean**  The y cell determines the marker.

[D045](#D045)  [D073](#D073)  [D253](#D253)  [D505](#D505)

<a id="D562"></a>
### D562   Geometry.pad

Patch.lean   42

```lean
def pad (j : ℕ) := (Slots.right M z j,Slots.left M z j+25)
```

**Mathematics**  Place the spacer for one block.

**Reading Lean**  Its endpoints use the right boundary and last local position.

[D045](#D045)  [D073](#D073)  [D474](#D474)  [D673](#D673)

<a id="D563"></a>
### D563   Geometry.keys

ReadOrder.lean   17

```lean
def keys := (Slots.table M z).map Prod.fst
```

**Mathematics**  List all block keys.

**Reading Lean**  Project the first component of each table entry.

[D045](#D045)  [D073](#D073)  [D292](#D292)  [D310](#D310)

<a id="D564"></a>
### D564   Pairing.signal

Pairing.lean   58–59

```lean
def signal (x : ℕ) (b : Bool) : Wiring :=
  if b then [(x,x+3),(x+2,x+5),(x+4,x+1)] else [(x,x+1),(x+2,x+3),(x+4,x+5)]
```

**Mathematics**  Each bit has a matching on six consecutive contacts.

**Reading Lean**  At base one the zero pairs are consecutive. The one pairs are separated by three. Both cover every contact exactly once.

[D079](#D079)  [D240](#D240)

<a id="D565"></a>
### D565   Geometry.select

ReadOrder.lean   12

```lean
def select (A : List Read) (i : ℕ) := A.filter (fun s => s.2.1 == i)
```

**Mathematics**  Select all reads of a particular cell.

**Reading Lean**  The literal's first component identifies it.

[D412](#D412)  [D419](#D419)

<a id="D566"></a>
### D566   Geometry.allReads

ReadOrder.lean   19

```lean
def allReads := (keys M z).flatMap (atKey M z)
```

**Mathematics**  Collect all reads in table order.

**Reading Lean**  Each key contributes its own group.

[D045](#D045)  [D073](#D073)  [D412](#D412)  [D563](#D563)  [D674](#D674)

<a id="D567"></a>
### D567   Geometry.terminal

WireNames.lean   12

```lean
def terminal (i k : ℕ) := 4*((i+k)*(i+k)+i)+5
```

**Mathematics**  Give each pin of each marker a numeric label.

**Reading Lean**  The quadratic expression incorporates both indices and separates terminals from contacts.



<a id="D568"></a>
### D568   Geometry.tie

Patch.lean   31–32

```lean
def tie (Y I x : ℕ) (shared value : Bool) :=
  ctl I shared value ++ (focus I shared).zip ((six (x+19) false true).map (dataPin Y))
```

**Mathematics**  Combine control connections and ordered data connections.

**Reading Lean**  The shared flag determines the source of the control wiring.

[D079](#D079)  [D240](#D240)  [D560](#D560)  [D675](#D675)  [D676](#D676)  [D677](#D677)

<a id="D569"></a>
### D569   Geometry.offset

Writers.lean   14

```lean
def offset (i : ℕ) := Slots.left M z (owner M z i)
```

**Mathematics**  Locate the start of the block owning a cell.

**Reading Lean**  First determine the key and then look up its offset.

[D045](#D045)  [D073](#D073)  [D474](#D474)  [D678](#D678)

<a id="D570"></a>
### D570   Geometry.fixedBit

Writers.lean   15

```lean
def fixedBit (i : ℕ) := decide (i ≠ x M z ∧ i ≠ 1)
```

**Mathematics**  Set the fixed bit except on the two named special indices.

**Reading Lean**  Decide turns the conjunction of inequalities into a Boolean.

[D045](#D045)  [D073](#D073)  [D503](#D503)

<a id="D571"></a>
### D571   Geometry.more

Patch.lean   34–35

```lean
def more (Y I x : ℕ) (B : List Read) :=
  ((List.range' 14 (6*B.length)).map (terminal I)).zip ((cables x B).map (dataPin Y))
```

**Mathematics**  Pair successive extra terminals with their data cables.

**Reading Lean**  The terminal range begins at 14 and has six places per read.

[D412](#D412)  [D560](#D560)  [D567](#D567)  [D679](#D679)

<a id="D572"></a>
### D572   Geometry.others

ReadOrder.lean   22–23

```lean
def others (i : ℕ) := (before (channel M z i) (offset M z i)).reverse ++
    after (channel M z i) (offset M z i)
```

**Mathematics**  Gather other reads outward from the owning block.

**Reading Lean**  The earlier portion is reversed before appending the later portion.

[D045](#D045)  [D073](#D073)  [D412](#D412)  [D414](#D414)  [D569](#D569)  [D680](#D680)  [D681](#D681)

<a id="D573"></a>
### D573   Pairing.Net.names

Net.lean   19

```lean
def names (G : List Gate) := G.map Prod.fst
```

**Mathematics**  List all destination addresses in gate order.

**Reading Lean**  Repeated destinations would be visible here. Network specifications require the correct consecutive window.

[D419](#D419)  [D443](#D443)

## Dependency depth 5

<a id="D574"></a>
### D574   Pairing.Net.encGates

Net.lean   13

```lean
abbrev encGates := encList encGate
```

**Mathematics**  Encode the gate list componentwise.

**Reading Lean**  encList lifts the single gate encoding to sequences.

[D682](#D682)

<a id="D575"></a>
### D575   Pairing.Net.encLits

Net.lean   14

```lean
abbrev encLits := encList encLit
```

**Mathematics**  Encode the output list of literals.

**Reading Lean**  The list order is the output port order.

[D683](#D683)

<a id="D576"></a>
### D576   Pairing.Net.Ordered

Net.lean   21–22

```lean
def Ordered (B : ℕ → Prop) (G : List Gate) :=
  ∀ P g R, G = P ++ g :: R → Inputs (fun x => B x ∨ x ∈ names P) g
```

**Mathematics**  Each gate may read only initial sources and earlier targets.

**Reading Lean**  The quantification considers every split at a gate. Names from the suffix are unavailable.

[D443](#D443)  [D573](#D573)  [D684](#D684)

<a id="D577"></a>
### D577   Pairing.Net.Holds

Net.lean   23–24

```lean
def Holds (v : Setting) (G : List Gate) :=
  ∀ g ∈ G, v g.1 = (read v g.2.1 && read v g.2.2)
```

**Mathematics**  A valuation satisfies every gate equation.

**Reading Lean**  Both signed reads occur on the same setting. Equality fixes the destination.

[D076](#D076)  [D419](#D419)  [D443](#D443)  [D509](#D509)

<a id="D578"></a>
### D578   fit

ShortUniform.lean   27

```lean
def fit (a : Input) (s : Name) := (s ++ zeroVertex (width a)).take (width a)
```

**Mathematics**  Pad with zeros and truncate to the required name width.

**Reading Lean**  Already well-formed names survive unchanged.

[D046](#D046)  [D082](#D082)  [D141](#D141)  [F28](#F28)

<a id="D579"></a>
### D579   joint

ShortRecords.lean   12

```lean
def joint (r : Obj) : Name := r.1 ++ r.2
```

**Mathematics**  Join a pair of words by concatenation.

**Reading Lean**  The order preserves the tail of a dart in the first half.

[D082](#D082)  [D488](#D488)

<a id="D580"></a>
### D580   readL

ShortIncidence.lean   53–54

```lean
def readL (a : Input) (l : Point) (x y : Bool) :=
  if Dart.codes (opt1 a l) x y then first a l else second a l
```

**Mathematics**  Choose the first or second dart using the requested code.

**Reading Lean**  The first comparison suffices once the offer test and public veto are in force.

[D046](#D046)  [D484](#D484)  [D486](#D486)  [D488](#D488)  [D642](#D642)  [D643](#D643)  [D685](#D685)

<a id="D581"></a>
### D581   getR

ShortRecords.lean   30–33

```lean
def getR (a : Input) (t : Name) : Obj :=
  let d := width a
  let u := t.drop 3
  peel a (if getX t then (u.drop d).take d else if getY t then (u.drop d).drop d else u.take d)
```

**Mathematics**  Select the indicated right field and split its name.

**Reading Lean**  Skip three header bits. x and y select the second and third fields, with the first as default.

[D046](#D046)  [D082](#D082)  [D141](#D141)  [D488](#D488)  [D490](#D490)  [D686](#D686)  [D687](#D687)

<a id="D582"></a>
### D582   validR

ShortIncidence.lean   31

```lean
def validR (a : Input) (r : Obj) := adj a r.1 r.2
```

**Mathematics**  A valid dart is an ordered adjacent pair.

**Reading Lean**  Both orientations are permitted by the symmetric adjacency predicate.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [D688](#D688)

<a id="D583"></a>
### D583   formR

ShortRecords.lean   18–20

```lean
def formR (a : Input) (p : Bool × Bool) (r : Obj) : Name :=
  let z := third p.1 p.2
  p.1 :: p.2 :: z :: (mask a z (joint r) ++ (mask a p.1 (joint r) ++ mask a p.2 (joint r)))
```

**Mathematics**  The right record contains three indicator bits and three masked fields.

**Reading Lean**  The derived third bit comes after x and y but controls the first name field.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [D579](#D579)  [D589](#D589)  [D689](#D689)

<a id="D584"></a>
### D584   actual

ShortIncidence.lean   33

```lean
def actual (a : Input) (r : Obj) := encode (tag a r.1 r.2)
```

**Mathematics**  The actual code is the encoding of the dart color.

**Reading Lean**  The argument is the decoded pair, so its claimed header cannot determine its true color.

[D046](#D046)  [D082](#D082)  [D488](#D488)  [D641](#D641)  [D690](#D690)

<a id="D585"></a>
### D585   readR

ShortIncidence.lean   56–57

```lean
def readR (r : Obj) (c : Bool) : Point :=
  (c, if c then if wordLt r.1 r.2 then r else r.swap else (r.1,r.1))
```

**Mathematics**  Recover either the tail vertex or the underlying ordered edge.

**Reading Lean**  The false branch duplicates the tail. The true branch orders the endpoints lexicographically.

[D082](#D082)  [D484](#D484)  [D488](#D488)  [F01](#F01)

<a id="D586"></a>
### D586   Double.base

DoubleGraph.lean   19

```lean
def base (x : ℕ) := x / 2
```

**Mathematics**  Strip a side tag by division by two.

**Reading Lean**  Both copies return the original vertex label.



<a id="D587"></a>
### D587   Double.keep

DoubleGraph.lean   21

```lean
def keep (i : Bool) (x : ℕ) := decide (color x = i)
```

**Mathematics**  Keep exactly the vertices of a specified side.

**Reading Lean**  Decide produces the Boolean used in the projection filter.

[D691](#D691)

<a id="D588"></a>
### D588   SmithReduction.step

RawStatement.lean   87–92

```lean
def step (values : List Bool) (gate : Op × List ℕ) : List Bool :=
  match gate with
  | (op, args) =>
    values ++ [interpretation op fun i => args[i.val]?.elim false (values.getD · false)]
```

**Mathematics**  Evaluate a gate and append its output to the current values.

**Reading Lean**  The pattern match supplies the operation and argument list for this instruction.



<a id="D589"></a>
### D589   mask

ShortRecords.lean   11

```lean
def mask (a : Input) (b : Bool) (w : Name) := if b then w else zeroVertex (width a)
```

**Mathematics**  A mask keeps a word if enabled and supplies zeros otherwise.

**Reading Lean**  The disabled field still occupies the full width.

[D046](#D046)  [D082](#D082)  [D141](#D141)  [F28](#F28)

<a id="D590"></a>
### D590   Tape.A

ShortTape.lean   14

```lean
def A := stop M z + 1
```

**Mathematics**  A is stored immediately after the left gates.

**Reading Lean**  The stamp writes this dedicated copy from port one.

[D045](#D045)  [D073](#D073)  [D280](#D280)

<a id="D591"></a>
### D591   Pairing.Script.cold

Script.lean   17

```lean
def cold : Lit := (0,false)
```

**Mathematics**  The positive literal at zero is the false constant.

**Reading Lean**  This convention relies on the explicit hypothesis v 0 = false.

[D419](#D419)

<a id="D592"></a>
### D592   Pairing.Script.hot

Script.lean   18

```lean
def hot : Lit := (0,true)
```

**Mathematics**  Complementing address zero gives true.

**Reading Lean**  The sign is the only difference from cold.

[D419](#D419)

<a id="D593"></a>
### D593   Tape.LV

ShortTape.lean   46

```lean
def LV := port (DL M z) 0
```

**Mathematics**  Left validity is port zero of the left network.

**Reading Lean**  The result is a literal that can be plugged into a selector.

[D045](#D045)  [D073](#D073)  [D419](#D419)  [D622](#D622)  [D692](#D692)

<a id="D594"></a>
### D594   Tape.RV

ShortTape.lean   47

```lean
def RV := port (DR M z) 0
```

**Mathematics**  Right validity is port zero of the right network.

**Reading Lean**  The address offset is already included in DR.

[D045](#D045)  [D073](#D073)  [D419](#D419)  [D619](#D619)  [D692](#D692)

<a id="D595"></a>
### D595   Tape.D

ShortTape.lean   48

```lean
def D := port (DL M z) 3
```

**Mathematics**  Leaf status comes from the fourth left port.

**Reading Lean**  Index three follows validity and the two offer flags.

[D045](#D045)  [D073](#D073)  [D419](#D419)  [D622](#D622)  [D692](#D692)

<a id="D596"></a>
### D596   Slots.mainKey

ShortSlots.lean   16

```lean
def mainKey (i : ℕ) := 5 + 2*i
```

**Mathematics**  Each writer gets an odd key starting at five.

**Reading Lean**  The five special keys precede this pair of arithmetic progressions.



<a id="D597"></a>
### D597   Slots.zeroKey

ShortSlots.lean   17

```lean
def zeroKey (i : ℕ) := 6 + 2*i
```

**Mathematics**  Each blanker gets the even key adjacent to its writer.

**Reading Lean**  Parity keeps the two key families disjoint.



<a id="D598"></a>
### D598   Pairing.Schedule.localName

HubStores.lean   14–15

```lean
def localName (a i : ℕ) := if i = 0 then a else i
```

**Mathematics**  Rename the local pivot to the designated boundary.

**Reading Lean**  Already shifted positive labels retain their names.



<a id="D599"></a>
### D599   Slots.stored

ShortStart.lean   12

```lean
def stored (i : ℕ) := place M z i (localState (m i))
```

**Mathematics**  Store the program selected by the mode in the correct interval.

**Reading Lean**  The mode is looked up by key before the local matching is placed.

[D045](#D045)  [D073](#D073)  [D248](#D248)  [D446](#D446)  [D693](#D693)  [D694](#D694)

<a id="D600"></a>
### D600   Slots.Cell

ShortSlots.lean   12

```lean
abbrev Cell := Node × Option Bool
```

**Mathematics**  A cell pairs a node with its current mode.

**Reading Lean**  The nested pair keeps the identifier and selector together.

[D291](#D291)

<a id="D601"></a>
### D601   Slots.keys

ShortGlobal.lean   21

```lean
def keys (A : List Cell) := A.map (fun c => c.1.1)
```

**Mathematics**  Extract the key of every cell.

**Reading Lean**  The two first projections strip the mode and selector.

[D291](#D291)  [D310](#D310)  [D600](#D600)

<a id="D602"></a>
### D602   Slots.X

ShortOccupancy.lean   9

```lean
def X : Node := (0,beginX M z)
```

**Mathematics**  X has persistent key zero.

**Reading Lean**  This key belongs to the physical second block. It is distinct from the target of a public center.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D310](#D310)  [D439](#D439)

<a id="D603"></a>
### D603   Slots.pre

ShortOccupancy.lean   19

```lean
abbrev pre : Option Bool := some false
```

**Mathematics**  The old endpoint is represented by some false.

**Reading Lean**  The presence of a Boolean distinguishes an endpoint from idle.



<a id="D604"></a>
### D604   Slots.Y

ShortOccupancy.lean   13

```lean
def Y : Node := (4,chooseY M z)
```

**Mathematics**  Y has persistent key four.

**Reading Lean**  It appears first in the physical table despite being visited after X.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D310](#D310)  [D438](#D438)

<a id="D605"></a>
### D605   Slots.off

ShortOccupancy.lean   20

```lean
abbrev off : Option Bool := none
```

**Mathematics**  Idle means no selected endpoint.

**Reading Lean**  The none constructor makes the three modes disjoint.



<a id="D606"></a>
### D606   Slots.V

ShortOccupancy.lean   12

```lean
def V : Node := (3,veto M z)
```

**Mathematics**  The public veto has key three.

**Reading Lean**  Its logical target is zero even though its storage key is three.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D310](#D310)  [D442](#D442)

<a id="D607"></a>
### D607   Slots.L

ShortOccupancy.lean   10

```lean
def L : Node := (1,check M z)
```

**Mathematics**  The left validity check has key one.

**Reading Lean**  It is armed in the initial configuration.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D310](#D310)  [D440](#D440)

<a id="D608"></a>
### D608   Slots.on

ShortOccupancy.lean   18

```lean
abbrev on : Option Bool := some true
```

**Mathematics**  The new endpoint is some true.

**Reading Lean**  This is a program mode, independent of the data bit stored on a ring.



<a id="D609"></a>
### D609   Slots.C

ShortOccupancy.lean   11

```lean
def C : Node := (2,finishC M z)
```

**Mathematics**  The closing choice C has key two.

**Reading Lean**  It controls the color of the reconstructed left object.

[D045](#D045)  [D073](#D073)  [D291](#D291)  [D310](#D310)  [D441](#D441)

<a id="D610"></a>
### D610   Slots.cells

ShortGlobal.lean   12–13

```lean
def cells (b : Gate → Node) (s : Option Bool) (Q : List Gate) :=
  Q.map fun g => (b g,s)
```

**Mathematics**  Construct cells for a list of gates in a common mode.

**Reading Lean**  Parameter b selects the kind of node, and s supplies the initial state.

[D291](#D291)  [D443](#D443)

<a id="D611"></a>
### D611   Visits.cost

ShortLength.lean   21

```lean
def cost (a : Action) := (localWord a).length + 4
```

**Mathematics**  A visit costs the length of its local word plus four.

**Reading Lean**  Two commands frame either end. A center visit therefore uses five commands.

[D079](#D079)  [D295](#D295)  [D480](#D480)

<a id="D612"></a>
### D612   Visits.marker

ShortTrace.lean   11–13

```lean
def marker : Action → ℕ → Option ℕ
  | .route _ _, _ => none
  | .center _ i _, k => if k = 2 then some i else none
```

**Mathematics**  Only offset two in a center visit carries a target.

**Reading Lean**  Zero-based counting makes this the middle command. A route has no such marker.

[D295](#D295)  [D310](#D310)  [D451](#D451)

<a id="D613"></a>
### D613   Pairing.Block.neg

Block.lean   20

```lean
def neg (l : Lit) : Lit := (l.1,!l.2)
```

**Mathematics**  Negating a literal flips just its sign.

**Reading Lean**  The wire address remains unchanged.

[D419](#D419)

<a id="D614"></a>
### D614   Tape.thirdGate

ShortTape.lean   31

```lean
def thirdGate : Gate := (T M z + 3,(x M z,true),(y M z,true))
```

**Mathematics**  The third indicator is the product of the complements of x and y.

**Reading Lean**  Its destination follows the first two right bits.

[D045](#D045)  [D073](#D073)  [D150](#D150)  [D419](#D419)  [D443](#D443)  [D503](#D503)  [D505](#D505)

<a id="D615"></a>
### D615   Pairing.Record.field

RecordField.lean   30–31

```lean
def field (o n b : ℕ) (h : Bool) (L : List Lit) : List Gate :=
  (List.range n).map fun i => (o+1+i,(b,!h),L.getD i Script.cold)
```

**Mathematics**  A field writes a list of literals masked by the selected polarity.

**Reading Lean**  Destinations run from o+1 through o+n. A missing source defaults to the false constant.

[D419](#D419)  [D443](#D443)  [D591](#D591)

<a id="D616"></a>
### D616   Tape.la

ShortTape.lean   26

```lean
def la := ((DL M z).2.drop 4).take (width z.val)
```

**Mathematics**  The first candidate name follows the four left flags.

**Reading Lean**  The slice has exactly one name width on valid network outputs.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D419](#D419)  [D443](#D443)  [D622](#D622)

<a id="D617"></a>
### D617   Tape.lb

ShortTape.lean   27

```lean
def lb := (((DL M z).2.drop 4).drop (width z.val)).take (width z.val)
```

**Mathematics**  Skip one further field for the second name.

**Reading Lean**  This is the candidate for color one.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D419](#D419)  [D443](#D443)  [D622](#D622)

<a id="D618"></a>
### D618   Tape.lc

ShortTape.lean   28

```lean
def lc := (((DL M z).2.drop 4).drop (width z.val)).drop (width z.val)
```

**Mathematics**  The last left field is the candidate for color two.

**Reading Lean**  After skipping both earlier fields, the remaining outputs suffice.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D419](#D419)  [D443](#D443)  [D622](#D622)

<a id="D619"></a>
### D619   Tape.DR

ShortTape.lean   20

```lean
def DR := M.right.D z (T M z)
```

**Mathematics**  Place the right network after address T.

**Reading Lean**  The supplied offset leaves the left tape and both flags undisturbed.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D150](#D150)  [D270](#D270)  [D271](#D271)  [D282](#D282)  [D422](#D422)  [D695](#D695)

<a id="D620"></a>
### D620   Tape.ra

ShortTape.lean   29

```lean
def ra := ((DR M z).2.drop 1).take (width z.val)
```

**Mathematics**  Read the tail name following right validity.

**Reading Lean**  This field is used for left color zero.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D419](#D419)  [D443](#D443)  [D619](#D619)

<a id="D621"></a>
### D621   Tape.rb

ShortTape.lean   30

```lean
def rb := ((DR M z).2.drop 1).drop (width z.val)
```

**Mathematics**  Read the underlying edge name after the tail field.

**Reading Lean**  The second slice supplies left color one.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D084](#D084)  [D141](#D141)  [D419](#D419)  [D443](#D443)  [D619](#D619)

<a id="D622"></a>
### D622   Tape.DL

ShortTape.lean   19

```lean
def DL := M.left.D z 0
```

**Mathematics**  The left network starts at offset zero.

**Reading Lean**  This places its first bit at positive address one.

[D045](#D045)  [D046](#D046)  [D073](#D073)  [D074](#D074)  [D084](#D084)  [D268](#D268)  [D269](#D269)  [D323](#D323)  [D422](#D422)  [D695](#D695)

<a id="D623"></a>
### D623   Tape.stamp

ShortTape.lean   21–23

```lean
def stamp : List Gate :=
  [(A M z,port (DL M z) 1,port (DL M z) 1),
   (T M z,port (DL M z) 2,port (DL M z) 2)]
```

**Mathematics**  Copy A and T using idempotent conjunctions.

**Reading Lean**  Each gate repeats the same source twice. These writes give the flags dedicated addresses.

[D045](#D045)  [D073](#D073)  [D150](#D150)  [D419](#D419)  [D443](#D443)  [D590](#D590)  [D622](#D622)  [D692](#D692)

<a id="D624"></a>
### D624   Tape.weave

Weave.lean   26–28

```lean
def weave : ℕ → (V → U) → Wires U
  | 0, b => rename (update b p (loc 2)) (M 0)
  | i+1, b => (b (a i),loc (2*i+4)) :: weave i (update b (a i) (loc (2*i+3)))
```

**Mathematics**  Build the fixed path wiring by cutting occurrences of command labels.

**Reading Lean**  Recursion updates the attachment map so that repeated cuts at one label use the correct intervening segments.

[D248](#D248)  [D307](#D307)

<a id="D625"></a>
### D625   Slots.addr

ShortSlots.lean   151

```lean
def addr (i : ℕ) := ((table M z).map Prod.fst).idxOf i
```

**Mathematics**  A physical address is the first position of a key in the table.

**Reading Lean**  The no-duplicate invariant makes this unambiguous for live nodes.

[D045](#D045)  [D073](#D073)  [D292](#D292)  [D310](#D310)

<a id="D626"></a>
### D626   Fast.data

Routes.lean   15–16

```lean
def data (a t x y : Bool) : Wiring :=
  [(0,25)] ++ signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 19 y
```

**Mathematics**  Data consists of one closing pair and four six-contact signals.

**Reading Lean**  The starts are 1, 7, 13 and 19 in physical order t, x, a, y. There is no fifth control read.

[D240](#D240)  [D564](#D564)

<a id="D627"></a>
### D627   Pairing.Schedule.fromLabel

HubSchedule.lean   27

```lean
def fromLabel (x : ℕ) : Op := ((false,true),(x,x))
```

**Mathematics**  Resolve the second endpoint as the mate of x.

**Reading Lean**  This emits the pair starting at x in its current orientation.

[D079](#D079)  [D312](#D312)

<a id="D628"></a>
### D628   Pairing.Schedule.toLabel

HubSchedule.lean   29

```lean
def toLabel (x : ℕ) : Op := ((true,false),(x,x))
```

**Mathematics**  Resolve the first endpoint as the mate of x.

**Reading Lean**  This reverses the orientation of the current pair for the pivot.

[D079](#D079)  [D312](#D312)

<a id="D629"></a>
### D629   Pairing.Schedule.plain

HubSchedule.lean   25

```lean
def plain (e : Wire) : Op := ((false,false),e)
```

**Mathematics**  Use the written pair without mate substitution.

**Reading Lean**  Both resolution flags are false.

[D079](#D079)  [D312](#D312)

<a id="D630"></a>
### D630   Pairing.Schedule.route

HubEvents.lean   23

```lean
def route (r : Routes) (b : Bool) := if b then right r else left r
```

**Mathematics**  Select the route to the requested endpoint.

**Reading Lean**  True selects the new side, false the old side.

[D240](#D240)  [D696](#D696)  [D697](#D697)  [D698](#D698)

<a id="D631"></a>
### D631   Fast.routes

Routes.lean   62

```lean
def routes : Routes := (start,before,(4,5),after)
```

**Mathematics**  Bundle the idle matching, two routes and center command.

**Reading Lean**  The center has endpoints four and five. This tuple is a concrete certificate checked by the route theorems.

[D079](#D079)  [D240](#D240)  [D649](#D649)  [D650](#D650)  [D696](#D696)  [D699](#D699)

<a id="D632"></a>
### D632   Pairing.Schedule.retreat

HubEvents.lean   26

```lean
def retreat (r : Routes) (b : Bool) := inverse (base r) (route r b)
```

**Mathematics**  Retrace an endpoint route to return to idle.

**Reading Lean**  The inverse operation needs the base matching to reconstruct the successive old mates.

[D240](#D240)  [D630](#D630)  [D696](#D696)  [D700](#D700)  [D701](#D701)

<a id="D633"></a>
### D633   Pairing.Schedule.link

HubEvents.lean   25

```lean
def link (r : Routes) (b : Bool) := if b then undo (side r false) (center r) else center r
```

**Mathematics**  Cross the center in either direction.

**Reading Lean**  The reverse link uses the command that undoes the forward step from the old side.

[D079](#D079)  [D696](#D696)  [D702](#D702)  [D703](#D703)  [D704](#D704)

<a id="D634"></a>
### D634   Slots.pFront

ShortOccupancy.lean   25–27

```lean
def pFront :=
  [turn (X M z) (x M z) false,load (Y M z) false,drop (X M z) true,
   turn (Y M z) (y M z) false,load (V M z) false,turn (V M z) 0 false]
```

**Mathematics**  The opening jobs turn X, arm Y, retire X and turn Y before the veto.

**Reading Lean**  In particular, X has reached idle at the moment when its first read is borrowed.

[D045](#D045)  [D073](#D073)  [D481](#D481)  [D503](#D503)  [D505](#D505)  [D602](#D602)  [D604](#D604)  [D606](#D606)  [D638](#D638)  [D705](#D705)  [D706](#D706)

<a id="D635"></a>
### D635   Slots.gateJob

ShortSlots.lean   89–90

```lean
def gateJob (g : Gate) :=
  [load (writer g) false,drop (blanker g) true,turn (writer g) g.1 false]
```

**Mathematics**  Three addressed jobs implement a write.

**Reading Lean**  The writer and blanker have distinct keys but refer to the same target.

[D419](#D419)  [D443](#D443)  [D444](#D444)  [D445](#D445)  [D481](#D481)  [D638](#D638)  [D705](#D705)  [D706](#D706)

<a id="D636"></a>
### D636   Slots.pSwitch

ShortOccupancy.lean   29–32

```lean
def pSwitch :=
  [load (C M z) true] ++ ((G0 M z).map fun g => load (writer g) true) ++
  ((F0 M z).map fun g => drop (writer g) true) ++
  [drop (Y M z) true,drop (V M z) true,drop (L M z) true]
```

**Mathematics**  The switch installs the reverse constraints before dropping the old ones.

**Reading Lean**  This is the addressed version of the logical change of description.

[D045](#D045)  [D073](#D073)  [D443](#D443)  [D444](#D444)  [D456](#D456)  [D464](#D464)  [D481](#D481)  [D604](#D604)  [D606](#D606)  [D607](#D607)  [D609](#D609)  [D705](#D705)  [D706](#D706)

<a id="D637"></a>
### D637   Slots.reverseJobs

ShortSlots.lean   26

```lean
def reverseJobs (p : List Job) := p.reverse.map backJob
```

**Mathematics**  Reverse the order and direction of all jobs.

**Reading Lean**  Mapping backJob does not change their addresses.

[D481](#D481)  [D707](#D707)

<a id="D638"></a>
### D638   Slots.turn

ShortSlots.lean   24

```lean
def turn (n : Node) (i : ℕ) (d : Bool) : Job := (n.1,.center n.2 i d)
```

**Mathematics**  An addressed turn pairs the node key with a center action.

**Reading Lean**  The selector comes from the node. Its target and direction are given separately.

[D291](#D291)  [D295](#D295)  [D310](#D310)  [D481](#D481)

<a id="D639"></a>
### D639   Undirected.Book.edge

LeafLookup.lean   11

```lean
def edge (a : Input) (u v : Name) := adj a u v && Cslib.BitString.wordLt u v
```

**Mathematics**  An edge name uses adjacent endpoints in increasing order.

**Reading Lean**  This selects one representative of the two orientations.

[D046](#D046)  [D082](#D082)  [D688](#D688)  [F01](#F01)

<a id="D640"></a>
### D640   Undirected.Book.alive

LeafLookup.lean   12

```lean
def alive (a : Input) (u : Name) := adj a u (fstN (a,u)) || adj a u (sndN (a,u))
```

**Mathematics**  A live vertex has at least one confirmed neighbor.

**Reading Lean**  Only two proposals need be tested even in an exponentially large graph.

[D046](#D046)  [D082](#D082)  [D320](#D320)  [D321](#D321)  [D688](#D688)

<a id="D641"></a>
### D641   tag

ShortIncidence.lean   15–17

```lean
def tag (a : Input) (u v : Name) : Fin 3 :=
  Dart.color (wordLt v u) (rank a u v) (rank a v u)
    (wordLt (Book.neighbor a u false) u)
```

**Mathematics**  The local color depends on ordering, the two ranks and the other comparison at the tail.

**Reading Lean**  These four Booleans supply precisely the conflict information needed by the recoloring rule.

[D046](#D046)  [D082](#D082)  [D708](#D708)  [D709](#D709)  [D710](#D710)  [F01](#F01)

<a id="D642"></a>
### D642   first

ShortIncidence.lean   37–38

```lean
def first (a : Input) (l : Point) : Obj :=
  if l.1 then l.2 else (l.2.1,Book.neighbor a l.2.1 false)
```

**Mathematics**  Choose the increasing dart at an edge or the first confirmed dart at a vertex.

**Reading Lean**  The tag selects which representation to read.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D488](#D488)  [D710](#D710)

<a id="D643"></a>
### D643   second

ShortIncidence.lean   40–41

```lean
def second (a : Input) (l : Point) : Obj :=
  if l.1 then l.2.swap else (l.2.1,Book.neighbor a l.2.1 true)
```

**Mathematics**  Choose the reverse dart at an edge or the second neighbor at a vertex.

**Reading Lean**  At a leaf the second color is supplied separately as a dummy.

[D046](#D046)  [D082](#D082)  [D484](#D484)  [D488](#D488)  [D710](#D710)

<a id="D644"></a>
### D644   Pairing.splice

SplicePoly.lean   53

```lean
def splice (W : Wiring) (e : Wire) := (contract W e).getD []
```

**Mathematics**  Contract a single bridge with an empty fallback.

**Reading Lean**  The optional result makes failure explicit before defaulting.

[D079](#D079)  [D240](#D240)  [D711](#D711)

<a id="D645"></a>
### D645   Steps.writeCenter

ShortSteps.lean   109–110

```lean
def writeCenter (H : Guard) (g : Gate) (Q : List Gate) : Center :=
  ⟨g.1,H ++ zeros Q,wr g,false⟩
```

**Mathematics**  Define the center that writes a gate.

**Reading Lean**  The guard adds zero tests for the remaining gates, and the target is the gate's output.

[D202](#D202)  [D310](#D310)  [D336](#D336)  [D419](#D419)  [D443](#D443)  [D451](#D451)  [D454](#D454)  [D463](#D463)

<a id="D646"></a>
### D646   SelectorBlock.new

SelectorBlock.lean   48

```lean
def new (a t x y : Bool) := old a y ^^ (t && !x)
```

**Mathematics**  Toggle the old selector value when t holds and x is false.

**Reading Lean**  Boolean exclusive or implements the toggle.

[D647](#D647)

<a id="D647"></a>
### D647   SelectorBlock.old

SelectorBlock.lean   46–47

```lean
def old (a y : Bool) := a && !y
```

**Mathematics**  The old selector holds when a is true and y is false.

**Reading Lean**  Only the outer two arguments are needed.



<a id="D648"></a>
### D648   Pairing.Passes

Command.lean   215–216

```lean
def Passes (n : ℕ) (A B : Wiring) :=
  ∀ f, Respects A f → Respects B f → ∀ i < n, f i = f 0
```

**Mathematics**  Two wirings pass if every coloring respecting both is constant on the first n positions.

**Reading Lean**  The shared comparison to position zero tests connectivity.

[D240](#D240)  [D241](#D241)  [D243](#D243)

<a id="D649"></a>
### D649   Fast.start

Routes.lean   14

```lean
def start : Wiring := (List.range 13).map fun i => (2*i,2*i+1)
```

**Mathematics**  Idle pairs consecutive contacts from zero through 25.

**Reading Lean**  The thirteen indices produce thirteen disjoint pairs.

[D079](#D079)  [D240](#D240)

<a id="D650"></a>
### D650   Fast.before

Routes.lean   24

```lean
def before : Wiring := prep ++ [(16,17),(3,20)]
```

**Mathematics**  The old route appends two commands to the common preparation.

**Reading Lean**  Its total length is eleven before framing.

[D079](#D079)  [D240](#D240)  [D712](#D712)

<a id="D651"></a>
### D651   Hub.Report

HubReport.lean   11

```lean
abbrev Report := (ℕ × ℕ) × List Bool
```

**Mathematics**  A board report contains coordinates and a bit list.

**Reading Lean**  A nested pair holds the location separately from the phases.



<a id="D652"></a>
### D652   ChordParity.Layout

ChordParity.lean   12–17

```lean
structure Layout (n l r : ℕ) : Prop where
  even : n % 2 = 0
  left : l % 2 = 1
  right : r % 2 = 1
  ordered : l < r
  inside : r < n
```

**Mathematics**  Specify a chord's admissible positions and parity.

**Reading Lean**  The record constrains the two tips relative to the ring length.



<a id="D653"></a>
### D653   Hub.Board.next

HubBoard.lean   36

```lean
def next (i k : ℕ) := if k+1 = B.size i then 0 else k+1
```

**Mathematics**  Advance one slot with cyclic wraparound.

**Reading Lean**  The last slot points to zero.

[D238](#D238)  [D379](#D379)

<a id="D654"></a>
### D654   Hub.Board.parent

HubBoard.lean   34

```lean
def parent (i : ℕ) := if i = 0 then 0 else B.pos 0 i
```

**Mathematics**  Use zero as the parent of ring zero and the corresponding parent position for each child.

**Reading Lean**  The conditional makes the formula uniform across all links.

[D238](#D238)  [D252](#D252)

<a id="D655"></a>
### D655   Hub.ChordRing.cycle

LeafRing.lean   27–28

```lean
def cycle (m : ℕ → Bool) : Pairing.Wiring :=
  (List.range C.n).flatMap fun i => if m i then [] else [(C.r+i,C.r+((i+1)%C.n))]
```

**Mathematics**  List the cycle edges that survive the matching.

**Reading Lean**  A true mark contributes an empty list. The successor is cyclic.

[D079](#D079)  [D240](#D240)  [D404](#D404)  [D517](#D517)  [D518](#D518)

<a id="D656"></a>
### D656   Hub.ChordRing.chord

LeafRing.lean   24

```lean
def chord := (C.r+C.l,C.r+(C.l+6))
```

**Mathematics**  Place the chord six steps from its left tip.

**Reading Lean**  The terminal count offsets both labels.

[D404](#D404)  [D517](#D517)  [D669](#D669)

<a id="D657"></a>
### D657   Hub.ChordRing.redirect

LeafRing.lean   26

```lean
def redirect (j i : ℕ) := if i == C.r+j then 0 else i
```

**Mathematics**  Redirect the selected local position to zero.

**Reading Lean**  Other labels remain unchanged.

[D404](#D404)  [D517](#D517)

<a id="D658"></a>
### D658   Geometry.contacts

WireNames.lean   98

```lean
def contacts := (List.range (Slots.span M z)).map contact
```

**Mathematics**  Enumerate the data contacts.

**Reading Lean**  One label is allocated per position of the span.

[D045](#D045)  [D073](#D073)  [D168](#D168)  [D528](#D528)

<a id="D659"></a>
### D659   Geometry.pinsAt

WireNames.lean   99

```lean
def pinsAt (i : ℕ) := (positive (chain M z i).ring.r).map (terminal i)
```

**Mathematics**  List all positive terminals on a given child.

**Reading Lean**  The special terminal zero is excluded.

[D045](#D045)  [D073](#D073)  [D256](#D256)  [D355](#D355)  [D403](#D403)  [D404](#D404)  [D567](#D567)

<a id="D660"></a>
### D660   Hub.Walk.step

HubWalk.lean   33–34

```lean
def step (G : Graph) (l : List ℕ) : List ℕ :=
  other G (l.getD 0 0) (l.getD 1 0) :: l
```

**Mathematics**  Extend the partially traced walk by a single vertex.

**Reading Lean**  The first two entries determine the next neighbor, which is prepended.

[D661](#D661)  [F03](#F03)

<a id="D661"></a>
### D661   Hub.Walk.other

HubWalk.lean   29–31

```lean
def other (G : Graph) (x y : ℕ) : ℕ :=
  (G.vertices.filter (fun z => G.adjBool x z && decide (z ≠ y))).getD 0 0
```

**Mathematics**  Choose a neighbor other than the previous vertex.

**Reading Lean**  The selected cycle makes this choice unique. A default keeps the function total.

[F03](#F03)  [F04](#F04)  [F14](#F14)

<a id="D662"></a>
### D662   Hub.Wiring.droppedGraph

HubState.lean   127–129

```lean
def droppedGraph (d : Code) : Graph :=
  ⟨[],(d.1,W.attach d.1) :: (d.2 ++
    (W.P.filter (fun z => decide (z ≠ d.1))).map (fun z => (W.h,z)))⟩
```

**Mathematics**  Record removed edges for the port selection and core matching.

**Reading Lean**  The chosen attachment is dropped along with the missing core edges and other spokes.

[D087](#D087)  [D193](#D193)  [D196](#D196)  [D198](#D198)  [D330](#D330)  [F03](#F03)

<a id="D663"></a>
### D663   Ring.alt

Ring.lean   13

```lean
def alt (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b
```

**Mathematics**  Alternate a bit and its complement.

**Reading Lean**  Parity of the position selects the phase.



<a id="D664"></a>
### D664   Ring.forced

Ring.lean   63–64

```lean
def forced (j i : ℕ) : Bool :=
  if i < j then alt false i else alt false (i-j)
```

**Mathematics**  Force an alternating pattern on each side of a gap.

**Reading Lean**  The second part resets the index at the gap.

[D663](#D663)

<a id="D665"></a>
### D665   Visits.Code

ShortCost.lean   13

```lean
abbrev Code := Sel × Bool × ℕ × Bool × Bool
```

**Mathematics**  Encode a visit by its selector, flags and target index.

**Reading Lean**  The nested product provides a uniform format for both actions.

[D310](#D310)

<a id="D666"></a>
### D666   Geometry.rowTags

MarkerIndex.lean   11–13

```lean
def rowTags (q : Visits.Code) : List ℕ :=
  if q.2.1 then [0,0,q.2.2.1+1,0,0] else if q.2.2.2.1 then List.replicate 19 0
  else List.replicate 15 0
```

**Mathematics**  Mark the central row of a write by the target index plus one.

**Reading Lean**  Other rows receive zero, reserving nonzero tags for centers.

[D310](#D310)  [D665](#D665)

<a id="D667"></a>
### D667   Visits.code

ShortCost.lean   17–19

```lean
def code : Action → Code
  | .route (b,r) d => (b,false,0,r,d)
  | .center b i d => (b,true,i,false,d)
```

**Mathematics**  Turn each route or center action into its record.

**Reading Lean**  Pattern matching assigns the flags and fills unused fields.

[D295](#D295)  [D310](#D310)  [D451](#D451)  [D665](#D665)

<a id="D668"></a>
### D668   ChordParity.Exit

ChordParity.lean   126–128

```lean
def Exit (n l r j : ℕ) (c : Bool) (m : ℕ → Bool) : Prop :=
  0 < j ∧ j < n ∧ j ≠ l ∧ j ≠ r ∧ Active n l r j c m
```

**Mathematics**  An exit is an active opening away from zero and from either chord endpoint.

**Reading Lean**  The conjunction puts the position inside the ring before checking the pattern.

[D713](#D713)

<a id="D669"></a>
### D669   Hub.ChordRing.l

LeafRing.lean   16

```lean
l : ℕ
```

**Mathematics**  Read the left chord position.

**Reading Lean**  The right tip is six slots farther.

[D517](#D517)

<a id="D670"></a>
### D670   Hub.Window.Joined

LeafExterior.lean   19–21

```lean
def Joined (C : ChordRing) (w : Pairing.Wiring) :=
  ∀ g h : Color ℕ, (∀ i < C.r, g (E.port i) = h i) → E.allows g → Respects w h →
    (∀ i < E.width, g i = h 0) ∧ (∀ i < C.r+C.n, h i = h 0)
```

**Mathematics**  The window and local wiring are joined if every compatible coloring is constant on both.

**Reading Lean**  The premise identifies their shared terminals.

[D240](#D240)  [D241](#D241)  [D243](#D243)  [D394](#D394)  [D395](#D395)  [D402](#D402)  [D404](#D404)  [D405](#D405)  [D517](#D517)  [D518](#D518)

<a id="D671"></a>
### D671   Hub.CompactChain.start

CompactChain.lean   10–15

```lean
def start : SmallChain where
  ring := Compact.base
  response := Compact.response
  exterior := Fast.writer
  ready := Fast.writer_ready
  cuts := Compact.cuts_writer
```

**Mathematics**  Start the chain with the compact ring and its writer exterior.

**Reading Lean**  The remaining fields supply readiness and disconnection proofs.

[D394](#D394)  [D404](#D404)  [D406](#D406)  [D517](#D517)  [D556](#D556)  [D557](#D557)  [D558](#D558)  [D714](#D714)  [D715](#D715)  [D716](#D716)  [D717](#D717)  [D718](#D718)

<a id="D672"></a>
### D672   Hub.SmallChain.push

EightChain.lean   109–114

```lean
def push (A : SmallChain) : SmallChain where
  ring := A.ring.eightGrow
  response := A.ring.eightGrowResponse A.response
  exterior a t x := (A.exterior a t x).add true A.ring.r
  ready a t x := (A.exterior a t x).ready_add true A.ring.many (A.ready a t x)
  cuts a t x := (A.exterior a t x).eightCuts_add A.ring (A.ready a t x) (A.cuts a t x)
```

**Mathematics**  Extend a certified chain by one read.

**Reading Lean**  The enlarged ring comes with updated response and exterior proofs.

[D255](#D255)  [D355](#D355)  [D394](#D394)  [D404](#D404)  [D406](#D406)  [D517](#D517)  [D556](#D556)  [D557](#D557)  [D558](#D558)  [D719](#D719)  [D720](#D720)  [D721](#D721)  [D722](#D722)

<a id="D673"></a>
### D673   Slots.right

ShortSlots.lean   153

```lean
def right (i : ℕ) := left M z i + 26
```

**Mathematics**  Locate the right boundary of a block.

**Reading Lean**  Each block occupies 26 positions.

[D045](#D045)  [D073](#D073)  [D474](#D474)

<a id="D674"></a>
### D674   Geometry.atKey

ReadOrder.lean   18

```lean
def atKey (j : ℕ) := four (Slots.left M z j) (Slots.resolve M z j)
```

**Mathematics**  Resolve a block and locate its four reads.

**Reading Lean**  The key fixes both the offset and the literals.

[D045](#D045)  [D073](#D073)  [D412](#D412)  [D474](#D474)  [D476](#D476)  [D723](#D723)

<a id="D675"></a>
### D675   Geometry.ctl

Patch.lean   24–25

```lean
def ctl (I : ℕ) (shared value : Bool) : Pairing.Wiring :=
  if shared then plugs I else rename (terminal I) (signal 7 value)
```

**Mathematics**  Supply control using shared plugs or a fixed signal.

**Reading Lean**  The flag selects which wiring to insert.

[D240](#D240)  [D307](#D307)  [D564](#D564)  [D567](#D567)  [D724](#D724)

<a id="D676"></a>
### D676   Geometry.focus

Patch.lean   27–29

```lean
def focus (I : ℕ) (shared : Bool) :=
  [terminal I 2,terminal I 3,terminal I 4,terminal I 5,terminal I 6,
   terminal I (if shared then 7 else 13)]
```

**Mathematics**  List the terminals serving the central read.

**Reading Lean**  Sharing changes the choice of the last contact.

[D567](#D567)

<a id="D677"></a>
### D677   Geometry.six

Patch.lean   9–11

```lean
def six (d : ℕ) (flip neg : Bool) :=
  let p := if neg then [0,3,4,1,2,5] else [0,1,2,3,4,5]
  p.map (fun i => d + (if flip then 5-i else i))
```

**Mathematics**  Order six pins according to direction and polarity.

**Reading Lean**  A local permutation handles negation before placement.



<a id="D678"></a>
### D678   Geometry.owner

Writers.lean   11–12

```lean
def owner (i : ℕ) :=
  if i = y M z then 4 else if i = x M z then 0 else if i = 1 then 2 else Slots.mainKey i
```

**Mathematics**  Choose the block key that owns a cell.

**Reading Lean**  Three distinguished cells receive special keys. Other cells use the main table.

[D045](#D045)  [D073](#D073)  [D503](#D503)  [D505](#D505)  [D596](#D596)

<a id="D679"></a>
### D679   Geometry.cables

Patch.lean   15

```lean
def cables (x : ℕ) (B : List Read) := B.flatMap (order6 x)
```

**Mathematics**  List all the cable endpoints for additional reads.

**Reading Lean**  Each entry expands into six ordered labels.

[D412](#D412)  [D725](#D725)

<a id="D680"></a>
### D680   Geometry.before

ReadOrder.lean   13

```lean
def before (A : List Read) (x : ℕ) := A.filter (fun s => decide (s.1 < x))
```

**Mathematics**  Retain reads before the owning block.

**Reading Lean**  The test compares starting offsets.

[D412](#D412)  [D419](#D419)

<a id="D681"></a>
### D681   Geometry.after

ReadOrder.lean   14

```lean
def after (A : List Read) (x : ℕ) := A.filter (fun s => decide (x+26 < s.1))
```

**Mathematics**  Retain reads beyond the owning block.

**Reading Lean**  The strict inequality excludes its right boundary.

[D412](#D412)  [D419](#D419)

## Dependency depth 6

<a id="D682"></a>
### D682   Pairing.Net.encGate

Net.lean   12

```lean
abbrev encGate := encProd encNat (encProd encLit encLit)
```

**Mathematics**  Encode a gate by a destination and two literal codes.

**Reading Lean**  The product nesting follows the Lean tuple.

[D683](#D683)

<a id="D683"></a>
### D683   Pairing.Block.encLit

BlockPoly.lean   16

```lean
abbrev encLit := encProd encNat encBool
```

**Mathematics**  Encode the address and sign of a literal.

**Reading Lean**  The Boolean factor records complementation.



<a id="D684"></a>
### D684   Pairing.Net.Inputs

Net.lean   20

```lean
def Inputs (B : ℕ → Prop) (g : Gate) := B g.2.1.1 ∧ B g.2.2.1
```

**Mathematics**  A gate is well sourced when both input addresses are available.

**Reading Lean**  The predicate B varies with the prefix used by Ordered.

[D419](#D419)  [D443](#D443)

<a id="D685"></a>
### D685   Dart.codes

DartColor.lean   33–34

```lean
def codes (k : Fin 3) (x y : Bool) : Bool :=
  (x == (k == 1)) && (y == (k == 2))
```

**Mathematics**  Code k has x indicating one and y indicating two.

**Reading Lean**  Both tests must agree. No element of Fin 3 has code 11.

[D708](#D708)

<a id="D686"></a>
### D686   getX

ShortRecords.lean   24

```lean
def getX (t : Name) := t.getD 0 false
```

**Mathematics**  Read the first right bit.

**Reading Lean**  The zero index locates x at the beginning of the record.

[D082](#D082)

<a id="D687"></a>
### D687   getY

ShortRecords.lean   25

```lean
def getY (t : Name) := t.getD 1 false
```

**Mathematics**  Read the second right bit.

**Reading Lean**  The index one locates y immediately after x.

[D082](#D082)

<a id="D688"></a>
### D688   Undirected.adj

LeafSource.lean   29

```lean
abbrev adj := undirectedEdge fstN sndN
```

**Mathematics**  Adjacency means a nonloop pair proposed in both directions.

**Reading Lean**  The instantiated proposal functions are circuit evaluations on the input.

[D046](#D046)  [D320](#D320)  [D321](#D321)  [F27](#F27)

<a id="D689"></a>
### D689   third

ShortRecords.lean   13

```lean
def third (x y : Bool) := !x && !y
```

**Mathematics**  The third indicator selects color zero.

**Reading Lean**  Both x and y must be false.



<a id="D690"></a>
### D690   encode

ShortIncidence.lean   19

```lean
def encode (i : Fin 3) : Bool × Bool := (i == 1, i == 2)
```

**Mathematics**  Encode a three-valued color by its last two indicators.

**Reading Lean**  The three outputs are 00, 10 and 01 in increasing color order.



<a id="D691"></a>
### D691   Double.color

DoubleGraph.lean   20

```lean
def color (x : ℕ) := decide (x % 2 = 1)
```

**Mathematics**  Recover a vertex's side tag from parity.

**Reading Lean**  Odd labels belong to the second copy.



<a id="D692"></a>
### D692   Undirected.Book.port

LeafTape.lean   27

```lean
def port (d : Data) (i : ℕ) := d.2.getD i cold
```

**Mathematics**  Read the output literal at index i.

**Reading Lean**  If the description is too short, getD returns the cold literal.

[D419](#D419)  [D422](#D422)  [D443](#D443)  [D591](#D591)

<a id="D693"></a>
### D693   Slots.place

ShortPlaced.lean   12

```lean
def place (i : ℕ) (W : Wiring) := rename (shift (left M z i)) W
```

**Mathematics**  Place a program matching at the block offset.

**Reading Lean**  shift treats the pivot specially. localName later connects the stored boundary.

[D045](#D045)  [D073](#D073)  [D240](#D240)  [D248](#D248)  [D307](#D307)  [D474](#D474)  [D479](#D479)

<a id="D694"></a>
### D694   Slots.localState

ShortCell.lean   65–67

```lean
def localState : Option Bool → Wiring
  | none => Fast.start
  | some b => side Fast.routes b
```

**Mathematics**  Choose the idle matching or an endpoint matching.

**Reading Lean**  The option type makes the idle case explicit.

[D240](#D240)  [D631](#D631)  [D649](#D649)  [D703](#D703)

<a id="D695"></a>
### D695   Pairing.Net.Uniform.D

Net.lean   45

```lean
D : α → ℕ → Data
```

**Mathematics**  The description generator accepts an instance and an offset.

**Reading Lean**  This Uniform field emits gates and output literals in the requested coordinate system.

[D267](#D267)  [D422](#D422)

<a id="D696"></a>
### D696   Pairing.Schedule.Routes

HubEvents.lean   13–15

```lean
abbrev Routes := Wiring × Wiring × Wire × Wiring
```

**Mathematics**  The route certificate contains four components.

**Reading Lean**  In order they are the base matching, old word, center command and new word.

[D079](#D079)  [D240](#D240)

<a id="D697"></a>
### D697   Pairing.Schedule.right

HubEvents.lean   21

```lean
def right (r : Routes) := r.2.2.2
```

**Mathematics**  Project the route to the new side.

**Reading Lean**  Following three second projections selects the final component.

[D079](#D079)  [D240](#D240)  [D696](#D696)

<a id="D698"></a>
### D698   Pairing.Schedule.left

HubEvents.lean   19

```lean
def left (r : Routes) := r.2.1
```

**Mathematics**  Project the route to the old side.

**Reading Lean**  The first component of the tail is the second component of the tuple.

[D079](#D079)  [D240](#D240)  [D696](#D696)

<a id="D699"></a>
### D699   Fast.after

Routes.lean   25

```lean
def after : Wiring := prep ++ [(4,5),(16,17),(5,9),(20,3),(9,16),(4,17)]
```

**Mathematics**  The new route appends six commands to the common preparation.

**Reading Lean**  The resulting endpoint agrees with crossing the center after the old route.

[D079](#D079)  [D240](#D240)  [D712](#D712)

<a id="D700"></a>
### D700   Pairing.inverse

HubTrace.lean   124–126

```lean
def inverse (W : Wiring) : Wiring → Wiring
  | [] => []
  | c::cs => inverse (step W c) cs ++ [undo W c]
```

**Mathematics**  Invert a word relative to the matching at its start.

**Reading Lean**  Recursively invert its tail after executing the head, then append the head's undo command.

[D079](#D079)  [D240](#D240)  [D308](#D308)  [D702](#D702)

<a id="D701"></a>
### D701   Pairing.Schedule.base

HubEvents.lean   18

```lean
def base (r : Routes) := r.1
```

**Mathematics**  Project the idle matching.

**Reading Lean**  Both outward routes use this same starting point.

[D079](#D079)  [D240](#D240)  [D696](#D696)

<a id="D702"></a>
### D702   Pairing.undo

HubTrace.lean   121–122

```lean
def undo (W : Wiring) (c : Wire) : Wire := (partner 0 W,c.2)
```

**Mathematics**  To undo a pivot, use the previous mate of zero and the second endpoint.

**Reading Lean**  The old matching is an argument because the command alone does not contain that mate.

[D079](#D079)  [D240](#D240)  [D471](#D471)

<a id="D703"></a>
### D703   Pairing.Schedule.side

HubEvents.lean   24

```lean
def side (r : Routes) (b : Bool) := (route r b).foldl step (base r)
```

**Mathematics**  Compute the matching at an endpoint.

**Reading Lean**  Fold the chosen commands from the common base.

[D079](#D079)  [D240](#D240)  [D308](#D308)  [D630](#D630)  [D696](#D696)  [D701](#D701)

<a id="D704"></a>
### D704   Pairing.Schedule.center

HubEvents.lean   20

```lean
def center (r : Routes) := r.2.2.1
```

**Mathematics**  Project the distinguished command crossing between endpoints.

**Reading Lean**  It is one wire in the certificate rather than a list of actions.

[D079](#D079)  [D240](#D240)  [D696](#D696)

<a id="D705"></a>
### D705   Slots.load

ShortSlots.lean   22

```lean
def load (n : Node) (d : Bool) : Job := (n.1,enter (n.2,d))
```

**Mathematics**  Load a keyed block at the requested side.

**Reading Lean**  The action is an entry route and the key is preserved.

[D291](#D291)  [D295](#D295)  [D310](#D310)  [D452](#D452)  [D481](#D481)

<a id="D706"></a>
### D706   Slots.drop

ShortSlots.lean   23

```lean
def drop (n : Node) (d : Bool) : Job := (n.1,leave (n.2,d))
```

**Mathematics**  Drop a keyed block from its current side.

**Reading Lean**  The exit route restores idle.

[D291](#D291)  [D295](#D295)  [D310](#D310)  [D453](#D453)  [D481](#D481)

<a id="D707"></a>
### D707   Slots.backJob

ShortSlots.lean   25

```lean
def backJob (j : Job) : Job := (j.1,inv j.2)
```

**Mathematics**  Invert an addressed job in place.

**Reading Lean**  Only the action is inverted. The physical key is unchanged.

[D295](#D295)  [D460](#D460)  [D481](#D481)

<a id="D708"></a>
### D708   Dart.color

DartColor.lean   10–15

```lean
def color (down rank rev otherDown : Bool) : Fin 3 :=
  if rank && (!down || !rev) then 1
  else if down && (!rank || (rev && !otherDown)) then 2
  else 0
```

**Mathematics**  Assign one of three colors by local rank and direction tests.

**Reading Lean**  The nested branches implement the priority rule for the former fourth color. Fin 3 also enforces the result range.



<a id="D709"></a>
### D709   Undirected.rank

LeafSelection.lean   71–73

```lean
def rank (a : Input) (u v : Name) : Bool :=
  adj a u (fstN (a,u)) && decide (v ≠ fstN (a,u))
```

**Mathematics**  A neighbor has rank one when a different first proposal is already confirmed.

**Reading Lean**  On actual darts this numbers distinct confirmed neighbors in proposal order.

[D046](#D046)  [D082](#D082)  [D320](#D320)  [D688](#D688)

<a id="D710"></a>
### D710   Undirected.Book.neighbor

LeafLookup.lean   13–14

```lean
def neighbor (a : Input) (u : Name) (x : Bool) :=
  if adj a u (fstN (a,u)) && !x then fstN (a,u) else sndN (a,u)
```

**Mathematics**  Select the first confirmed neighbor or the second proposal.

**Reading Lean**  When the first proposal fails the second supplies the first available choice. The caller establishes validity where required.

[D046](#D046)  [D082](#D082)  [D320](#D320)  [D321](#D321)  [D688](#D688)

<a id="D711"></a>
### D711   Pairing.contract

Pairing.lean   152–158

```lean
def contract (ws : Wiring) (bridge : Wire) : Option Wiring :=
  let a := partner bridge.1 ws
  let b := partner bridge.2 ws
  if a == bridge.2 || a == bridge.1 || b == bridge.2 then none
  else some ((a,b) :: removeAt bridge.1 (removeAt bridge.2 ws))
```

**Mathematics**  Replace two pairs meeting a bridge by a pair of their remaining ends.

**Reading Lean**  The optional result signals when the partner tests prevent contraction.

[D079](#D079)  [D240](#D240)  [D471](#D471)  [D472](#D472)

<a id="D712"></a>
### D712   Fast.prep

Routes.lean   22–23

```lean
def prep : Wiring :=
  [(8,9),(12,13),(14,15),(22,23),(8,13),(20,21),(2,3),(10,11),(9,1)]
```

**Mathematics**  The common preparation contains nine pivot commands.

**Reading Lean**  These are in execution order. The prefix verification checks the intermediate matchings as well as the endpoint.

[D079](#D079)  [D240](#D240)

<a id="D713"></a>
### D713   ChordParity.Active

ChordParity.lean   59–63

```lean
def Active (n l r j : ℕ) (chordOmitted : Bool) (m : ℕ → Bool) : Prop :=
  if chordOmitted then
    m 0 = false ∧ m (n-1) = false ∧ Gap l m ∧ Gap r m ∧ Gap j m ∧
    ∀ i, i+1 < n → i+1 ≠ l → i+1 ≠ r → i+1 ≠ j → m (i+1) = !m i
  else TwoGaps n j m
```

**Mathematics**  Express the constraints imposed by an opening on a chorded ring.

**Reading Lean**  The pattern depends on whether the chord itself is omitted.

[D726](#D726)  [D727](#D727)

<a id="D714"></a>
### D714   Hub.Compact.base

Compact.lean   14–21

```lean
def base : ChordRing where
  r := 14
  many := by decide
  n := 34
  l := 11
  parity := ⟨by decide,by decide,by decide,by decide,by decide⟩
  body := wires
  cover := by decide +kernel
```

**Mathematics**  Start with a ring of length 34, 14 terminals and a chord from 11 to 17.

**Reading Lean**  The explicit fields allow checking the numerical constraints by evaluation.

[D240](#D240)  [D247](#D247)  [D403](#D403)  [D517](#D517)  [D652](#D652)  [D728](#D728)

<a id="D715"></a>
### D715   Hub.Compact.response

Compact.lean   141–152

```lean
def response : ResponseSpec base where
  target b := ChordCore.target (!b)
  project b := project (!b)
  bound b i hi := project_bound _ ⟨i,hi⟩
  terminal := by
    intro b i hi
    change i < 14
    cases b <;> simp [ChordCore.target,signal,ends] at hi <;> omega
  realizes b f := by
    have h := passive_iff (!b) f
    rw [Bool.not_not] at h
    exact h
```

**Mathematics**  Give the passive response of the base ring.

**Reading Lean**  The input phase is complemented when selecting its target and projection.

[D240](#D240)  [D241](#D241)  [D243](#D243)  [D247](#D247)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D521](#D521)  [D554](#D554)  [D556](#D556)  [D663](#D663)  [D714](#D714)  [D729](#D729)  [D740](#D740)

<a id="D716"></a>
### D716   Fast.writer

Outside.lean   76–77

```lean
def writer (a t x : Bool) : Hub.Window :=
  ⟨32,port,Respects (outside a t x)⟩
```

**Mathematics**  Model the writer by a 32-position window.

**Reading Lean**  The exterior matching restricts the admissible colorings.

[D241](#D241)  [D243](#D243)  [D394](#D394)  [D730](#D730)  [D731](#D731)

<a id="D717"></a>
### D717   Fast.writer_ready

Outside.lean   79–87

```lean
theorem writer_ready (a t x : Bool) : (writer a t x).Ready 14
```

**Mathematics**  The writer window satisfies readiness for 14 terminals.

**Reading Lean**  The theorem is uniform in all three control bits.

[D557](#D557)  [D716](#D716)

<a id="D718"></a>
### D718   Hub.Compact.cuts_writer

Compact.lean   178–179

```lean
theorem cuts_writer (a t x : Bool) : (Fast.writer a t x).Cuts base
```

**Mathematics**  The writer exterior obstructs every exit of the base ring.

**Reading Lean**  This is the base case for preserving the obstruction through additional reads.

[D558](#D558)  [D714](#D714)  [D716](#D716)

<a id="D719"></a>
### D719   Hub.ChordRing.eightGrow

EightPassive.lean   68–76

```lean
def eightGrow : ChordRing where
  r := C.r+6
  many := by omega
  n := C.n+8
  l := C.l
  parity := ⟨by have := C.parity.even; omega,C.parity.left,C.parity.right,
    C.parity.ordered,by have := C.parity.inside; omega⟩
  body := C.eightAppendBody
  cover := C.eightAppend_cover
```

**Mathematics**  Add eight ring positions and six terminals.

**Reading Lean**  The chord location stays fixed while the body wiring expands.

[D240](#D240)  [D247](#D247)  [D403](#D403)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D652](#D652)  [D669](#D669)  [D732](#D732)  [D733](#D733)

<a id="D720"></a>
### D720   Hub.ChordRing.eightGrowResponse

EightPassive.lean   275–285

```lean
def eightGrowResponse : ResponseSpec (C.eightGrow) where
  target b := S.target b ++ signal C.r (!b)
  project := C.eightReadProjection S
  bound := C.eightRead_bound S
  terminal b i hi := by
    change i < C.r+6
    rw [ends_append,List.mem_append] at hi
    rcases hi with ht|hs
    · have := S.terminal b i ht; omega
    · cases b <;> simp [signal,ends] at hs <;> omega
  realizes := C.eightResponse_iff S
```

**Mathematics**  Extend the old passive response by one signal.

**Reading Lean**  The projection and equivalence certify the behavior of the eight added positions.

[D079](#D079)  [D240](#D240)  [D241](#D241)  [D243](#D243)  [D247](#D247)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D521](#D521)  [D556](#D556)  [D564](#D564)  [D663](#D663)  [D719](#D719)  [D734](#D734)  [D735](#D735)  [D736](#D736)  [D737](#D737)

<a id="D721"></a>
### D721   Hub.SmallChain.response

EightChain.lean   95

```lean
response : ResponseSpec ring
```

**Mathematics**  Select the passive response proof of a small chain.

**Reading Lean**  Its type depends on the stored ring.

[D355](#D355)  [D406](#D406)  [D556](#D556)

<a id="D722"></a>
### D722   Hub.Window.add

ReadWindow.lean   33–37

```lean
def add (r : ℕ) : Window where
  width := E.width+6
  port i := if i < r then E.port i else E.width+(i-r)
  allows g := E.allows (E.close rev g) ∧
    g (E.width+1) = g (E.width+2) ∧ g (E.width+3) = g (E.width+4) ∧ g (E.output rev) = g 0
```

**Mathematics**  Enlarge a window by six places.

**Reading Lean**  Old pins retain their locations. New pins occupy the appended range.

[D241](#D241)  [D394](#D394)  [D395](#D395)  [D402](#D402)  [D405](#D405)  [D738](#D738)  [D739](#D739)

<a id="D723"></a>
### D723   Geometry.four

ReadOrder.lean   10–11

```lean
def four (x : ℕ) (b : Sel) : List Read :=
  [(x+1,b.2.1),(x+7,b.2.2.1),(x+13,b.1),(x+19,b.2.2.2)]
```

**Mathematics**  Lay out four six-pin reads in physical order.

**Reading Lean**  The literal order is t, x, a, y with offsets 1, 7, 13 and 19.

[D310](#D310)  [D412](#D412)  [D419](#D419)

<a id="D724"></a>
### D724   Geometry.plugs

Patch.lean   21–22

```lean
def plugs (Y : ℕ) :=
  [(terminal Y 9,contact 30),(terminal Y 11,contact 32),(terminal Y 13,contact 34)]
```

**Mathematics**  Connect three shared terminals to the corresponding data contacts.

**Reading Lean**  The three pairs implement the borrowing connection.

[D528](#D528)  [D567](#D567)

<a id="D725"></a>
### D725   Geometry.order6

Patch.lean   13

```lean
def order6 (x : ℕ) (s : Read) := six s.1 (decide (x < s.1)) s.2.2
```

**Mathematics**  Orient the six endpoints of one read.

**Reading Lean**  Relative position determines direction, and the literal determines polarity.

[D412](#D412)  [D419](#D419)  [D677](#D677)

## Dependency depth 7

<a id="D726"></a>
### D726   ChordParity.Gap

ChordParity.lean   40

```lean
def Gap (i : ℕ) (m : ℕ → Bool) : Prop := m (i-1) = false ∧ m i = false
```

**Mathematics**  A gap has both neighboring edges unmarked.

**Reading Lean**  The two indices lie immediately before and at the position.



<a id="D727"></a>
### D727   Ring.TwoGaps

Ring.lean   59–61

```lean
def TwoGaps (n j : ℕ) (m : ℕ → Bool) : Prop :=
  m 0 = false ∧ m (n-1) = false ∧ m (j-1) = false ∧ m j = false ∧
    ∀ i, i+1 < n → i+1 ≠ j → m (i+1) = !m i
```

**Mathematics**  Require gaps at zero and j with alternating marks elsewhere.

**Reading Lean**  The explicit boundary conditions handle the wraparound.



<a id="D728"></a>
### D728   Hub.Compact.wires

Compact.lean   12

```lean
def wires : Pairing.Wiring := [(15,24),(17,29),(19,34),(20,45),(21,26),(23,27),(30,43),(32,39),(37,41),(38,47),(1,42),(2,40),(3,36),(4,44),(5,22),(6,35),(7,18),(8,16),(9,28),(10,46),(11,33),(12,13)]
```

**Mathematics**  Specify the compact ring's internal pairs.

**Reading Lean**  The literal edge list fixes the finite base gadget.

[D079](#D079)  [D240](#D240)

<a id="D729"></a>
### D729   Hub.Compact.project

Compact.lean   90–93

```lean
def project (y : Bool) (i : ℕ) :=
  (if y then [0,0,8,8,6,6,4,4,4,4,0,0,4,4,8,8,0,0,10,10,6,6,2,2,10,10,2,2,0,0,4,4,10,10] else [0,8,8,4,4,10,10,2,2,8,8,2,2,8,8,4,4,2,2,10,10,3,3,0,0,2,2,0,0,4,4,10,10,0])[i]?.getD 0
```

**Mathematics**  Specify which terminal supplies each internal color.

**Reading Lean**  The phase selects one of two lookup tables.



<a id="D730"></a>
### D730   Fast.port

Outside.lean   12

```lean
def port (i : ℕ) := [0,5,19,22,23,20,21,24,26,27,28,29,30,31][i]?.getD 0
```

**Mathematics**  Locate each terminal in the writer window.

**Reading Lean**  The lookup has a default for indices outside the list.



<a id="D731"></a>
### D731   Fast.outside

Outside.lean   14–16

```lean
def outside (a t x : Bool) :=
  let r := removeAt 0 thirdRow
  r ++ [(0,31)] ++ signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 25 a
```

**Mathematics**  Form the exterior matching after opening the writer.

**Reading Lean**  The remaining row connections are joined to the argument signals.

[D079](#D079)  [D240](#D240)  [D348](#D348)  [D472](#D472)  [D564](#D564)

<a id="D732"></a>
### D732   Hub.ChordRing.eightAppendBody

EightPassive.lean   31

```lean
def eightAppendBody := Tape.rename C.eightEmbed C.body ++ Tape.rename C.eightCell Eight.wires
```

**Mathematics**  Combine the old body and the eight-position cell.

**Reading Lean**  The two renamings place the pieces in a common numbering.

[D248](#D248)  [D307](#D307)  [D517](#D517)  [D545](#D545)  [D741](#D741)  [D742](#D742)  [D743](#D743)

<a id="D733"></a>
### D733   Hub.ChordRing.eightAppend_cover

EightPassive.lean   44–66

```lean
theorem eightAppend_cover :
    (ends ((C.pos C.l,C.pos (C.l+6)) :: C.eightAppendBody)).Perm
      (positive (C.r+6) ++ (positive (C.n+8)).map C.pos)
```

**Mathematics**  The enlarged body and chord have the required endpoint multiset.

**Reading Lean**  Permutation expresses exact coverage with multiplicities.

[D247](#D247)  [D403](#D403)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D669](#D669)  [D732](#D732)  [D744](#D744)

<a id="D734"></a>
### D734   Hub.ResponseSpec.target

LeafPassive.lean   11

```lean
target : Bool → Pairing.Wiring
```

**Mathematics**  Read the terminal wiring simulated at a given phase.

**Reading Lean**  This field specifies the target of the passive equivalence.

[D240](#D240)  [D517](#D517)  [D556](#D556)

<a id="D735"></a>
### D735   Hub.ChordRing.eightReadProjection

EightPassive.lean   223–226

```lean
def eightReadProjection (b : Bool) (i : ℕ) :=
  if i < C.n then S.project b i else
    let u := Eight.pick b (i-C.n)
    if u < 14 then C.r+(u-8) else S.project b 0
```

**Mathematics**  Extend the terminal projection across the enlarged ring.

**Reading Lean**  Old positions use the original projection. The added cell uses its local table.

[D404](#D404)  [D517](#D517)  [D518](#D518)  [D556](#D556)  [D745](#D745)  [D746](#D746)

<a id="D736"></a>
### D736   Hub.ChordRing.eightRead_bound

EightPassive.lean   228–235

```lean
theorem eightRead_bound (b : Bool) (i : ℕ) (_hi : i < C.n+8) :
    C.eightReadProjection S b i < C.r+6
```

**Mathematics**  The extended projection lies in the enlarged terminal range.

**Reading Lean**  The hypothesis covers all old and new cycle positions.

[D404](#D404)  [D517](#D517)  [D518](#D518)  [D556](#D556)  [D735](#D735)

<a id="D737"></a>
### D737   Hub.ChordRing.eightResponse_iff

EightPassive.lean   246–273

```lean
theorem eightResponse_iff (b : Bool) (g : Color ℕ) :
    Respects ((C.eightGrow).physical 0 false (Ring.alt b)) g ↔
      Respects (S.target b ++ signal C.r (!b)) g ∧
      ∀ i < C.n+8, g (C.pos i) = g (C.eightReadProjection S b i)
```

**Mathematics**  The enlarged ring simulates its old target plus another read.

**Reading Lean**  The equivalence describes both the boundary response and the colors of internal positions.

[D079](#D079)  [D240](#D240)  [D241](#D241)  [D243](#D243)  [D404](#D404)  [D517](#D517)  [D518](#D518)  [D521](#D521)  [D556](#D556)  [D564](#D564)  [D663](#D663)  [D719](#D719)  [D734](#D734)  [D735](#D735)  [D744](#D744)

<a id="D738"></a>
### D738   Hub.Window.close

ReadWindow.lean   31

```lean
def close (g : Color ℕ) (i : ℕ) := if i = 0 then g (E.input rev) else g i
```

**Mathematics**  Feed the new input back into position zero.

**Reading Lean**  The updated color function leaves other indices alone.

[D241](#D241)  [D394](#D394)  [D747](#D747)

<a id="D739"></a>
### D739   Hub.Window.output

ReadWindow.lean   29

```lean
def output := if rev then E.width else E.width+5
```

**Mathematics**  Choose the outgoing end of the added six-pin group.

**Reading Lean**  Reversing orientation exchanges the extremes.

[D394](#D394)  [D405](#D405)

## Dependency depth 8

<a id="D740"></a>
### D740   Hub.Compact.physical

Compact.lean   25

```lean
abbrev physical := base.physical
```

**Mathematics**  Use the physical wiring of the base compact ring.

**Reading Lean**  The abbreviation leaves the opening and marks as arguments.

[D240](#D240)  [D521](#D521)  [D714](#D714)

<a id="D741"></a>
### D741   Hub.ChordRing.eightEmbed

EightPassive.lean   15–16

```lean
def eightEmbed (i : ℕ) : ℕ :=
  if i < C.r then i else i+6
```

**Mathematics**  Make space for six new terminals.

**Reading Lean**  Existing terminal labels stay fixed and internal labels shift by six.

[D404](#D404)  [D517](#D517)

<a id="D742"></a>
### D742   Hub.ChordRing.eightCell

EightPassive.lean   11–13

```lean
def eightCell (i : ℕ) : ℕ :=
  if i < 8 then C.pos (C.n+i) else if i < 14 then C.r+(i-8)
  else C.pos 0
```

**Mathematics**  Place the added cell in the extended ring.

**Reading Lean**  The cases distinguish new positions, extra terminals and the connection back to the ring.

[D404](#D404)  [D517](#D517)  [D518](#D518)  [D744](#D744)

<a id="D743"></a>
### D743   Hub.Eight.wires

Eight.lean   11

```lean
def wires : Pairing.Wiring := [(0,7),(1,12),(2,13),(3,10),(4,11),(5,8),(6,9)]
```

**Mathematics**  List the seven pairs of the extension cell.

**Reading Lean**  These labels are local before embedding.

[D079](#D079)  [D240](#D240)

<a id="D744"></a>
### D744   Hub.ChordRing.pos

ReadMount.lean   12

```lean
def pos (i : ℕ) := C.r+6+i
```

**Mathematics**  Number a cycle position after extending the terminal bank.

**Reading Lean**  The old terminal count plus six is the new offset.

[D404](#D404)  [D517](#D517)

<a id="D745"></a>
### D745   Hub.ResponseSpec.project

LeafPassive.lean   12

```lean
project : Bool → ℕ → ℕ
```

**Mathematics**  Read the map assigning internal positions to terminals.

**Reading Lean**  The first argument selects the phase.

[D517](#D517)  [D556](#D556)

<a id="D746"></a>
### D746   Hub.Eight.pick

Eight.lean   13–15

```lean
def pick (b : Bool) (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 7 then (if b then 14 else 12)
  else [0,12,13,10,11,8,9][i]?.getD 12
```

**Mathematics**  Locate the source of a new cell position's color.

**Reading Lean**  The two extremes depend on the phase and the other choices use a table.



<a id="D747"></a>
### D747   Hub.Window.input

ReadWindow.lean   28

```lean
def input := if rev then E.width+5 else E.width
```

**Mathematics**  Choose the incoming end of the added group.

**Reading Lean**  Orientation exchanges the roles of the first and sixth pins.

[D394](#D394)  [D405](#D405)

## Appendix   /   CSLib Frontier

Each entry here comes from CSLib Frontier. This appendix includes the directly reached declarations once each. Links between entries stay within that selection. The Lean project pins the library in lake-manifest.json.

<a id="F01"></a>
### F01   Cslib.BitString.wordLt

CSLib Frontier   /   WordCount.lean   319–324

```lean
def wordLt (x y : List Bool) : Bool :=
  (List.range x.length).any fun i =>
    ((List.range i).all fun j => x.getD j false == y.getD j false) &&
      (!x.getD i false && y.getD i false)
```

**Mathematics**  Compare equal-width words by the first differing bit.

**Reading Lean**  The existential search requires agreement at every earlier position. False comes before true.



<a id="F02"></a>
### F02   Cslib.Complexity.CircuitCode

CSLib Frontier   /   EvaluationTime.lean   141–142

```lean
abbrev CircuitCode : Type := List (Op × List ℕ) × List ℕ
```

**Mathematics**  A circuit code consists of operations with input indices and a list of outputs.

**Reading Lean**  The abbreviation specifies a representation. Evaluation handles the details of circuit interpretation.



<a id="F03"></a>
### F03   Cslib.Complexity.Graph

CSLib Frontier   /   Graph.lean   97–104

```lean
@[ext]
structure Graph where
  /-- The declared vertices of the graph, possibly with repetitions. -/
  vertices : List ℕ
  /-- The declared edges of the graph as pairs of vertex identifiers. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited
```

**Mathematics**  A graph is given by lists of vertex labels and endpoint pairs.

**Reading Lean**  These are raw records. Adjacency and induction impose the simple graph interpretation.



<a id="F04"></a>
### F04   Cslib.Complexity.Graph.adjBool

CSLib Frontier   /   Graph.lean   204–208

```lean
def adjBool (G : Graph) (u v : ℕ) : Bool :=
  decide (u ≠ v) &&
    (G.edges.any (fun e => decide (e = (u, v))) || G.edges.any (fun e => decide (e = (v, u))))
```

**Mathematics**  Test whether two distinct labels are joined in either recorded order.

**Reading Lean**  The test does not itself require membership in the vertex list.

[F03](#F03)  [F09](#F09)

<a id="F05"></a>
### F05   Cslib.Complexity.Graph.chainBool

CSLib Frontier   /   Hamiltonian.lean   373–375

```lean
def chainBool (r : ℕ → ℕ → Bool) (p : List ℕ) : Bool :=
  (List.range (p.length - 1)).all fun i => r (p.getD i 0) (p.getD (i + 1) 0)
```

**Mathematics**  Check all consecutive steps of a linear path.

**Reading Lean**  The range has one fewer position than the list and omits closure.

[F03](#F03)

<a id="F06"></a>
### F06   Cslib.Complexity.Graph.cycleChainBool

CSLib Frontier   /   Hamiltonian.lean   390–394

```lean
def cycleChainBool (r : ℕ → ℕ → Bool) (p : List ℕ) : Bool :=
  (List.range p.length).all fun i =>
    r (p.getD i 0) (p.getD (if i + 1 = p.length then 0 else i + 1) 0)
```

**Mathematics**  Check consecutive steps cyclically.

**Reading Lean**  The last index returns to the first. A separate length bound excludes short lists.

[F03](#F03)

<a id="F07"></a>
### F07   Cslib.Complexity.Graph.decodeVertexList

CSLib Frontier   /   Graph.lean   395–400

```lean
def decodeVertexList (V : List ℕ) (w : List Bool) : List ℕ :=
  (List.range V.dedup.length).map fun a =>
    V.getD ((List.range V.length).countP fun c => w.getD (V.length * a + c) false) 0
```

**Mathematics**  Read one block per distinct vertex and use its number of ones as an index.

**Reading Lean**  The row width uses the original list length. Out-of-range indices give label zero.

[F03](#F03)

<a id="F08"></a>
### F08   Cslib.Complexity.Graph.distinctVertices

CSLib Frontier   /   Graph.lean   154–156

```lean
def distinctVertices (G : Graph) : List ℕ :=
  selectDistinct G.vertices (List.replicate G.vertices.length true)
```

**Mathematics**  Obtain the distinct vertex labels.

**Reading Lean**  Selection uses the full vertex list with every position enabled.

[F03](#F03)  [F14](#F14)

<a id="F09"></a>
### F09   Cslib.Complexity.Graph.edges

CSLib Frontier   /   Graph.lean   103

```lean
edges : List (ℕ × ℕ)
```

**Mathematics**  Read the graph's endpoint records.

**Reading Lean**  A repeated record does not create another simple edge.

[F03](#F03)

<a id="F10"></a>
### F10   Cslib.Complexity.Graph.enumeratesBool

CSLib Frontier   /   Graph.lean   361–365

```lean
def enumeratesBool (V p : List ℕ) : Bool :=
  (V.all fun v => p.any fun u => decide (u = v)) &&
    (p.all fun u => V.any fun v => decide (v = u)) &&
    p.zipIdx.all fun e => decide (p.idxOf e.1 = e.2)
```

**Mathematics**  Check that the proposed list covers precisely the given labels without repetition.

**Reading Lean**  Both containment checks compare supports. Each entry must also sit at its own first occurrence.

[F03](#F03)

<a id="F11"></a>
### F11   Cslib.Complexity.Graph.induced

CSLib Frontier   /   Graph.lean   128–130

```lean
def Graph.induced (G : Graph) : SimpleGraph {v // v ∈ G.vertices} :=
  G.toSimpleGraph.induce {v | v ∈ G.vertices}
```

**Mathematics**  Restrict the simple graph to declared labels.

**Reading Lean**  The vertex type contains a label and its membership proof.

[F03](#F03)  [F13](#F13)  [F14](#F14)

<a id="F12"></a>
### F12   Cslib.Complexity.Graph.instDecidableRelInducedAdj

CSLib Frontier   /   Graph.lean   220–222

```lean
instance instDecidableRelInducedAdj (G : Graph) : DecidableRel G.induced.Adj := fun u v =>
  decidable_of_iff (G.adjBool u v = true) (by rw [adjBool_eq_true_iff, induced_adj])
```

**Mathematics**  Supply a decision procedure for induced adjacency.

**Reading Lean**  The Boolean edge test is transported through a proved equivalence.

[F03](#F03)  [F04](#F04)  [F11](#F11)  [F14](#F14)

<a id="F13"></a>
### F13   Cslib.Complexity.Graph.toSimpleGraph

CSLib Frontier   /   Graph.lean   116–119

```lean
def Graph.toSimpleGraph (G : Graph) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ G.edges
```

**Mathematics**  Form a simple graph on all natural labels from the edge records.

**Reading Lean**  The library constructor removes loops and symmetrizes the relation.

[F03](#F03)  [F09](#F09)

<a id="F14"></a>
### F14   Cslib.Complexity.Graph.vertices

CSLib Frontier   /   Graph.lean   101

```lean
vertices : List ℕ
```

**Mathematics**  Read the list of declared vertex labels.

**Reading Lean**  The data type permits repetitions.

[F03](#F03)

<a id="F15"></a>
### F15   Cslib.Complexity.Leaf

CSLib Frontier   /   Subclasses.lean   569–573

```lean
def Leaf : (ℕ × CircuitCode × CircuitCode) → List Bool → Prop :=
  leafRel Prod.fst (fun p => let ⟨⟨n, cN₁, _⟩, u⟩ := p; evalCircuitCode n cN₁ u)
    (fun p => let ⟨⟨n, _, cN₂⟩, u⟩ := p; evalCircuitCode n cN₂ u)
```

**Mathematics**  Circuit LEAF uses the first component as width and evaluates two circuit descriptions for neighbors.

**Reading Lean**  Applying leafRel supplies the common answer condition, including the fallback at zero.

[F02](#F02)  [F22](#F22)  [F24](#F24)

<a id="F16"></a>
### F16   Cslib.Complexity.PPA

CSLib Frontier   /   Subclasses.lean   311–320

```lean
def PPA (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime N₁ (encProd enc encBits) encBits ∧
    ComputableInPolyTime N₂ (encProd enc encBits) encBits ∧
    PreservesWidth n N₁ ∧ PreservesWidth n N₂ ∧
    SearchReducible enc enc R (leafRel n N₁ N₂)}
```

**Mathematics**  PPA consists of FNP relations reducible to the indicated implicit leaf relation.

**Reading Lean**  The existential witnesses include a polynomial width, two efficient width-preserving proposal functions and a search reduction.

[F19](#F19)  [F24](#F24)  [F29](#F29)  [F34](#F34)

<a id="F17"></a>
### F17   Cslib.Complexity.SearchComplete

CSLib Frontier   /   TFNP.lean   428–433

```lean
def SearchComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (S : β → List Bool → Prop) : Prop :=
  S ∈ 𝒞 encB ∧ SearchHard 𝒞 encB S
```

**Mathematics**  A problem is complete for a class when it belongs to the class and is hard for it.

**Reading Lean**  The conjunction uses the same relation and input encoding twice. Its two parts are proved in opposite reduction directions.

[F18](#F18)

<a id="F18"></a>
### F18   Cslib.Complexity.SearchHard

CSLib Frontier   /   TFNP.lean   421–426

```lean
def SearchHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (S : β → List Bool → Prop) : Prop :=
  HardUnder (fun enc => SearchReducible enc encB) @𝒞 S
```

**Mathematics**  Hardness means that the entire class reduces to S.

**Reading Lean**  SearchReducible is instantiated by the two encodings. Membership is a separate assertion.

[F19](#F19)

<a id="F19"></a>
### F19   Cslib.Complexity.SearchReducible

CSLib Frontier   /   TFNP.lean   412–419

```lean
def SearchReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (R : α → List Bool → Prop)
    (S : β → List Bool → Prop) : Prop :=
  ∃ (f : α → β) (g : α × List Bool → List Bool), ComputableInPolyTime f encA encB ∧
    ComputableInPolyTime g (encProd encA encBits) encBits ∧
      (∀ a, a ∈ searchDomain R → f a ∈ searchDomain S) ∧ ∀ a w, S (f a) w → R a (g (a, w))
```

**Mathematics**  A search reduction maps instances forward and solutions back in polynomial time.

**Reading Lean**  The decoder receives the original instance as well as the target answer. The domain implication guarantees solvability where needed, and every valid target answer must work.

[F29](#F29)

<a id="F20"></a>
### F20   Cslib.Complexity.encGraph

CSLib Frontier   /   Graph.lean   106–109

```lean
enc_structure encGraph : Graph where
  vertices : (encList encNat),
  edges : (encList (encProd encNat encNat))
```

**Mathematics**  Encode a graph by the two encodings of its fields.

**Reading Lean**  The structure encoding records lists of naturals and lists of endpoint pairs.

[F03](#F03)  [F09](#F09)  [F14](#F14)

<a id="F21"></a>
### F21   Cslib.Complexity.encLeaf

CSLib Frontier   /   Subclasses.lean   546–549

```lean
abbrev encLeaf : (ℕ × CircuitCode × CircuitCode) ↪ List Bool :=
  encProd encUnary (encProd encCode encCode)
```

**Mathematics**  The source code uses unary width and a pair of circuit codes.

**Reading Lean**  The encoding makes the width polynomially bounded in the input length.

[F02](#F02)  [F34](#F34)

<a id="F22"></a>
### F22   Cslib.Complexity.evalCircuitCode

CSLib Frontier   /   Subclasses.lean   505–507

```lean
def evalCircuitCode (n : ℕ) (code : CircuitCode) (u : List Bool) : List Bool :=
  padBits n (evalCircuitOutputs code u)
```

**Mathematics**  Evaluate a proposal circuit and adjust the output width to n.

**Reading Lean**  This ensures proposal names have the prescribed length.

[F02](#F02)  [F25](#F25)

<a id="F23"></a>
### F23   Cslib.Complexity.hasOddDegree

CSLib Frontier   /   Principles.lean   294–297

```lean
def hasOddDegree (N₁ N₂ : α × List Bool → List Bool) (a : α) (u : List Bool) : Bool :=
  undirectedEdge N₁ N₂ a u (N₁ (a, u)) !=
    (undirectedEdge N₁ N₂ a u (N₂ (a, u)) && decide (N₂ (a, u) ≠ N₁ (a, u)))
```

**Mathematics**  A vertex is odd when exactly one distinct proposal gives a confirmed edge.

**Reading Lean**  The second contribution excludes a duplicate before the Boolean inequality is tested.

[F27](#F27)

<a id="F24"></a>
### F24   Cslib.Complexity.leafRel

CSLib Frontier   /   Principles.lean   299–302

```lean
def leafRel (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool) (a : α) (u : List Bool) : Prop :=
  u.length = n a ∧ (hasOddDegree N₁ N₂ a u == decide (u ≠ zeroVertex (n a))) = true
```

**Mathematics**  A solution has the correct width and odd degree exactly when it is nonzero.

**Reading Lean**  At zero the comparison requires even degree. At every other name it requires odd degree.

[F23](#F23)  [F28](#F28)

<a id="F25"></a>
### F25   Cslib.Complexity.padBits

CSLib Frontier   /   Subclasses.lean   484–486

```lean
def padBits (n : ℕ) (w : List Bool) : List Bool :=
  w.take n ++ zeroVertex (n - w.length)
```

**Mathematics**  Truncate to the specified width or append zeros if short.

**Reading Lean**  Truncated subtraction gives no extra padding on long words.

[F28](#F28)

<a id="F26"></a>
### F26   Cslib.Complexity.unaryBlocks

CSLib Frontier   /   Graph.lean   324–327

```lean
def unaryBlocks (m N : ℕ) (f : ℕ → ℕ) : List Bool :=
  (List.range N).map fun j => decide (j % m < f (j / m))
```

**Mathematics**  Generate unary blocks up to a total output length.

**Reading Lean**  Quotient identifies a row and remainder identifies a position within the row.



<a id="F27"></a>
### F27   Cslib.Complexity.undirectedEdge

CSLib Frontier   /   Principles.lean   274–277

```lean
def undirectedEdge (N₁ N₂ : α × List Bool → List Bool) (a : α) (u v : List Bool) : Bool :=
  decide (u ≠ v ∧ (N₁ (a, u) = v ∨ N₂ (a, u) = v) ∧ (N₁ (a, v) = u ∨ N₂ (a, v) = u))
```

**Mathematics**  Require distinct endpoints and a reciprocal proposal.

**Reading Lean**  Both directions are checked even if both circuits name the same neighbor.



<a id="F28"></a>
### F28   Cslib.Complexity.zeroVertex

CSLib Frontier   /   Principles.lean   79–80

```lean
def zeroVertex (n : ℕ) : List Bool := List.replicate n false
```

**Mathematics**  The designated vertex is the all-false word of length n.

**Reading Lean**  The list replication defines the empty word as well when n is zero.



<a id="F29"></a>
### F29   Turing.MultiTapeTM.ComputableInPolyTime

CSLib Frontier   /   PolyTime.lean   55–66

```lean
structure ComputableInPolyTime {α β : Type*} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) : Prop where
  /-- Polynomially bounded time and space bounds and a machine computing `f` within them. -/
  exists_bounds : ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s
```

**Mathematics**  An efficient function has a machine with polynomial time and space bounds.

**Reading Lean**  The structure ties input and output to explicit encodings. Its witness must work on every encoded input.



<a id="F30"></a>
### F30   Turing.MultiTapeTM.Decoder

CSLib Frontier   /   Basic.lean   39–46

```lean
structure Decoder {α : Type} (enc : α ↪ List Bool) where
  /-- The decoded value of any word. -/
  decode : List Bool → α
  /-- Decoding inverts the encoding. -/
  decode_enc (a : α) : decode (enc a) = a
  /-- Decoding has independent cost and encoded-output degrees, including zero. -/
  computable : ∃ d e, ComputableInDegree decode encBits enc d e
```

**Mathematics**  A decoder has a total reading function, a round-trip guarantee and a computational bound.

**Reading Lean**  The type fixes the encoding. Correct reading is promised on strings actually produced by it.



<a id="F31"></a>
### F31   Turing.MultiTapeTM.Decoder.decode

CSLib Frontier   /   Basic.lean   42

```lean
decode : List Bool → α
```

**Mathematics**  Extract the total reading function.

**Reading Lean**  An arbitrary string has some decoded value even when malformed.

[F30](#F30)

<a id="F32"></a>
### F32   Turing.MultiTapeTM.Decoder.list

CSLib Frontier   /   Decoder.lean   192–202

```lean
def list (D : Decoder enc) : Decoder (encList enc) where
  decode w := (frames w).map D.decode
  decode_enc l := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a _ => D.decode_enc a
  computable := by
    obtain ⟨d, e, h⟩ := D.computable
    exact ((ComputableInPolyTime.map h.computableInPolyTime).comp
      computableInDegree_frames.computableInPolyTime).exists_degree
```

**Mathematics**  Decode a list by splitting it into frames and decoding each element.

**Reading Lean**  The remaining fields lift correctness and complexity to the whole list.

[F30](#F30)  [F31](#F31)

<a id="F33"></a>
### F33   Turing.MultiTapeTM.Decoder.nat

CSLib Frontier   /   Nat.lean   27–35

```lean
def nat : Decoder encNat where
  decode := ofBits
  -- A tactic proof keeps the foundational binary-digit lemma a proof-only dependency.
  decode_enc n := by exact Nat.foldr_bit_bits n
  computable :=
    (ComputableInO.bitsToNat.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))).exists_degree
```

**Mathematics**  Decode natural numbers from their bits.

**Reading Lean**  The record includes the round-trip and cost proofs for this binary representation.

[F30](#F30)

<a id="F34"></a>
### F34   Turing.MultiTapeTM.encUnary

CSLib Frontier   /   Unary.lean   18–20

```lean
@[expose] public def encUnary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun m n h => by simpa using congrArg List.length h⟩
```

**Mathematics**  A unary encoding uses n true bits.

**Reading Lean**  Injectivity follows by applying list length to an equality of codes.



<a id="index"></a>
## Alphabetical index

* [D092   Accepted](#D092)
* [D584   actual](#D584)
* [D319   after](#D319)
* [D051   AllOdd](#D051)
* [D054   Another](#D054)
* [D009   another_tour](#D009)
* [D317   before](#D317)
* [D418   certificate](#D418)
* [D083   change](#D083)
* [D316   checkL](#D316)
* [D427   checkR](#D427)
* [D554   ChordCore.target](#D554)
* [D713   ChordParity.Active](#D713)
* [D668   ChordParity.Exit](#D668)
* [D726   ChordParity.Gap](#D726)
* [D652   ChordParity.Layout](#D652)
* [F01   Cslib.BitString.wordLt](#F01)
* [F02   Cslib.Complexity.CircuitCode](#F02)
* [F20   Cslib.Complexity.encGraph](#F20)
* [F21   Cslib.Complexity.encLeaf](#F21)
* [F22   Cslib.Complexity.evalCircuitCode](#F22)
* [F03   Cslib.Complexity.Graph](#F03)
* [F04   Cslib.Complexity.Graph.adjBool](#F04)
* [F05   Cslib.Complexity.Graph.chainBool](#F05)
* [F06   Cslib.Complexity.Graph.cycleChainBool](#F06)
* [F07   Cslib.Complexity.Graph.decodeVertexList](#F07)
* [F08   Cslib.Complexity.Graph.distinctVertices](#F08)
* [F09   Cslib.Complexity.Graph.edges](#F09)
* [F10   Cslib.Complexity.Graph.enumeratesBool](#F10)
* [F11   Cslib.Complexity.Graph.induced](#F11)
* [F12   Cslib.Complexity.Graph.instDecidableRelInducedAdj](#F12)
* [F13   Cslib.Complexity.Graph.toSimpleGraph](#F13)
* [F14   Cslib.Complexity.Graph.vertices](#F14)
* [F23   Cslib.Complexity.hasOddDegree](#F23)
* [F15   Cslib.Complexity.Leaf](#F15)
* [F24   Cslib.Complexity.leafRel](#F24)
* [F25   Cslib.Complexity.padBits](#F25)
* [F16   Cslib.Complexity.PPA](#F16)
* [F17   Cslib.Complexity.SearchComplete](#F17)
* [F18   Cslib.Complexity.SearchHard](#F18)
* [F19   Cslib.Complexity.SearchReducible](#F19)
* [F26   Cslib.Complexity.unaryBlocks](#F26)
* [F27   Cslib.Complexity.undirectedEdge](#F27)
* [F28   Cslib.Complexity.zeroVertex](#F28)
* [D485   Dart.allowed](#D485)
* [D685   Dart.codes](#D685)
* [D708   Dart.color](#D708)
* [D586   Double.base](#D586)
* [D147   Double.build](#D147)
* [D691   Double.color](#D691)
* [D100   Double.cycles](#D100)
* [D143   Double.encTour](#D143)
* [D102   Double.Input](#D102)
* [D106   Double.Input.M](#D106)
* [D274   Double.Input.odd](#D274)
* [D273   Double.Input.p](#D273)
* [D275   Double.Input.route](#D275)
* [D371   Double.Input.sideCycle](#D371)
* [D112   Double.Input.splice_equiv](#D112)
* [D229   Double.Input.split](#D229)
* [D230   Double.Input.split_bijective](#D230)
* [D587   Double.keep](#D587)
* [D214   Double.Marked](#D214)
* [D111   Double.Marked.doubled](#D111)
* [D107   Double.Marked.graph](#D107)
* [D228   Double.Marked.inside](#D228)
* [D108   Double.Marked.mark](#D108)
* [D272   Double.Marked.output](#D272)
* [D430   Double.Marked.project](#D430)
* [D276   Double.Marked.recover](#D276)
* [D215   Double.Marked.Route](#D215)
* [D431   Double.Marked.select](#D431)
* [D223   Double.Marked.u](#D223)
* [D370   Double.Marked.unmarked](#D370)
* [D224   Double.Marked.v](#D224)
* [D105   Double.markedCycles](#D105)
* [D429   Double.splice](#D429)
* [D227   Double.tag](#D227)
* [D690   encode](#D690)
* [D142   encRaw](#D142)
* [D035   encSMITH](#D035)
* [D699   Fast.after](#D699)
* [D650   Fast.before](#D650)
* [D626   Fast.data](#D626)
* [D508   Fast.judge](#D508)
* [D510   Fast.left](#D510)
* [D731   Fast.outside](#D731)
* [D730   Fast.port](#D730)
* [D712   Fast.prep](#D712)
* [D631   Fast.routes](#D631)
* [D649   Fast.start](#D649)
* [D348   Fast.thirdRow](#D348)
* [D716   Fast.writer](#D716)
* [D717   Fast.writer_ready](#D717)
* [D642   first](#D642)
* [D578   fit](#D578)
* [D324   flagA](#D324)
* [D425   flagD](#D425)
* [D325   flagT](#D325)
* [D436   formL](#D436)
* [D583   formR](#D583)
* [D356   Geometry.activeW](#D356)
* [D681   Geometry.after](#D681)
* [D526   Geometry.agrees](#D526)
* [D566   Geometry.allReads](#D566)
* [D212   Geometry.assemble](#D212)
* [D335   Geometry.assembled](#D335)
* [D515   Geometry.assignment](#D515)
* [D674   Geometry.atKey](#D674)
* [D529   Geometry.bankPins](#D529)
* [D680   Geometry.before](#D680)
* [D120   Geometry.blockGraph](#D120)
* [D117   Geometry.board](#D117)
* [D561   Geometry.borrow](#D561)
* [D127   Geometry.bridges](#D127)
* [D399   Geometry.Bridges](#D399)
* [D047   Geometry.build](#D047)
* [D679   Geometry.cables](#D679)
* [D256   Geometry.chain](#D256)
* [D414   Geometry.channel](#D414)
* [D409   Geometry.child](#D409)
* [D033   Geometry.commands_eq](#D033)
* [D528   Geometry.contact](#D528)
* [D658   Geometry.contacts](#D658)
* [D027   Geometry.counts](#D027)
* [D201   Geometry.coupled](#D201)
* [D675   Geometry.ctl](#D675)
* [D527   Geometry.Data](#D527)
* [D560   Geometry.dataPin](#D560)
* [D410   Geometry.dataSide](#D410)
* [D048   Geometry.decode](#D048)
* [D020   Geometry.decode_ok](#D020)
* [D149   Geometry.decodeKnown](#D149)
* [D028   Geometry.degrees](#D028)
* [D099   Geometry.diagram](#D099)
* [D209   Geometry.Diagram](#D209)
* [D513   Geometry.Diagram.cover](#D513)
* [D512   Geometry.Diagram.D](#D512)
* [D349   Geometry.Diagram.paired](#D349)
* [D511   Geometry.Diagram.W](#D511)
* [D017   Geometry.doubled_equiv](#D017)
* [D254   Geometry.Exposure](#D254)
* [D417   Geometry.extensions](#D417)
* [D384   Geometry.extent](#D384)
* [D408   Geometry.extra](#D408)
* [D132   Geometry.f](#D132)
* [D104   Geometry.family](#D104)
* [D401   Geometry.feed](#D401)
* [D570   Geometry.fixedBit](#D570)
* [D413   Geometry.fixedData](#D413)
* [D206   Geometry.flags](#D206)
* [D676   Geometry.focus](#D676)
* [D723   Geometry.four](#D723)
* [D115   Geometry.frame](#D115)
* [D231   Geometry.Frame](#D231)
* [D553   Geometry.Frame.Access](#D553)
* [D236   Geometry.Frame.atCore](#D236)
* [D234   Geometry.Frame.B](#D234)
* [D542   Geometry.Frame.chord](#D542)
* [D522   Geometry.Frame.chordBit](#D522)
* [D387   Geometry.Frame.chords](#D387)
* [D246   Geometry.Frame.core](#D246)
* [D496   Geometry.Frame.decode](#D496)
* [D499   Geometry.Frame.degree](#D499)
* [D498   Geometry.Frame.endpoints](#D498)
* [D232   Geometry.Frame.ends](#D232)
* [D539   Geometry.Frame.endSlot](#D539)
* [D333   Geometry.Frame.expand](#D333)
* [D375   Geometry.Frame.first](#D375)
* [D114   Geometry.Frame.Hole](#D114)
* [D242   Geometry.Frame.kept](#D242)
* [D383   Geometry.Frame.last](#D383)
* [D353   Geometry.Frame.Matching](#D353)
* [D497   Geometry.Frame.one_out](#D497)
* [D332   Geometry.Frame.PairedEnds](#D332)
* [D502   Geometry.Frame.PairedEnds.D](#D502)
* [D334   Geometry.Frame.PairedEnds.pairs](#D334)
* [D501   Geometry.Frame.PairedEnds.W](#D501)
* [D200   Geometry.Frame.PairedEnds.wiring](#D200)
* [D250   Geometry.Frame.port](#D250)
* [D495   Geometry.Frame.ports](#D495)
* [D244   Geometry.Frame.redirect](#D244)
* [D382   Geometry.Frame.S](#D382)
* [D119   Geometry.Frame.Test](#D119)
* [D376   Geometry.Frame.tipList](#D376)
* [D122   Geometry.Frame.write](#D122)
* [D018   Geometry.full_test](#D018)
* [D015   Geometry.graph_exact](#D015)
* [D257   Geometry.ground](#D257)
* [D258   Geometry.harness](#D258)
* [D053   Geometry.Hubs](#D053)
* [D259   Geometry.ids](#D259)
* [D393   Geometry.index](#D393)
* [D524   Geometry.junctions](#D524)
* [D563   Geometry.keys](#D563)
* [D139   Geometry.L](#D139)
* [D208   Geometry.layout](#D208)
* [D415   Geometry.lead](#D415)
* [D007   Geometry.leaf_reduces](#D007)
* [D210   Geometry.leafTapes](#D210)
* [D098   Geometry.leafTours](#D098)
* [D354   Geometry.Lift](#D354)
* [D213   Geometry.links](#D213)
* [D361   Geometry.Links](#D361)
* [D388   Geometry.loom](#D388)
* [D005   Geometry.main](#D005)
* [D253   Geometry.mark](#D253)
* [D016   Geometry.marked_equiv](#D016)
* [D125   Geometry.markers](#D125)
* [D385   Geometry.markers_nd](#D385)
* [D571   Geometry.more](#D571)
* [D263   Geometry.n](#D263)
* [D559   Geometry.occurrences](#D559)
* [D569   Geometry.offset](#D569)
* [D019   Geometry.openings](#D019)
* [D126   Geometry.Openings](#D126)
* [D725   Geometry.order6](#D725)
* [D572   Geometry.others](#D572)
* [D101   Geometry.outputGraph](#D101)
* [D678   Geometry.owner](#D678)
* [D562   Geometry.pad](#D562)
* [D396   Geometry.Palette](#D396)
* [D525   Geometry.palette](#D525)
* [D362   Geometry.passive_test](#D362)
* [D350   Geometry.phases](#D350)
* [D389   Geometry.piece](#D389)
* [D659   Geometry.pinsAt](#D659)
* [D094   Geometry.place](#D094)
* [D724   Geometry.plugs](#D724)
* [D516   Geometry.position](#D516)
* [D024   Geometry.ppaHard](#D024)
* [D397   Geometry.program](#D397)
* [D123   Geometry.publicEnd](#D123)
* [D124   Geometry.publicMove](#D124)
* [D398   Geometry.Punctured](#D398)
* [D131   Geometry.r](#D131)
* [D262   Geometry.R](#D262)
* [D412   Geometry.Read](#D412)
* [D140   Geometry.reads](#D140)
* [D097   Geometry.realization](#D097)
* [D544   Geometry.rowName](#D544)
* [D666   Geometry.rowTags](#D666)
* [D352   Geometry.runPath](#D352)
* [D565   Geometry.select](#D565)
* [D237   Geometry.shape](#D237)
* [D400   Geometry.signals](#D400)
* [D677   Geometry.six](#D677)
* [D032   Geometry.size_formula](#D032)
* [D249   Geometry.skeleton](#D249)
* [D266   Geometry.slots](#D266)
* [D411   Geometry.spacers](#D411)
* [D550   Geometry.tags](#D550)
* [D567   Geometry.terminal](#D567)
* [D568   Geometry.tie](#D568)
* [D416   Geometry.ties](#D416)
* [D029   Geometry.unbounded](#D029)
* [D090   Geometry.wires](#D090)
* [D543   Geometry.word](#D543)
* [D489   getC](#D489)
* [D318   getL](#D318)
* [D581   getR](#D581)
* [D686   getX](#D686)
* [D687   getY](#D687)
* [D095   goodLeaf](#D095)
* [D238   Hub.Board](#D238)
* [D380   Hub.Board.children](#D380)
* [D386   Hub.Board.core](#D386)
* [D514   Hub.Board.decode](#D514)
* [D540   Hub.Board.edge](#D540)
* [D377   Hub.Board.free](#D377)
* [D541   Hub.Board.link](#D541)
* [D392   Hub.Board.loc](#D392)
* [D653   Hub.Board.next](#D653)
* [D654   Hub.Board.parent](#D654)
* [D532   Hub.Board.point](#D532)
* [D252   Hub.Board.pos](#D252)
* [D533   Hub.Board.positions](#D533)
* [D520   Hub.Board.read](#D520)
* [D378   Hub.Board.rings](#D378)
* [D379   Hub.Board.size](#D379)
* [D390   Hub.Board.write](#D390)
* [D517   Hub.ChordRing](#D517)
* [D545   Hub.ChordRing.body](#D545)
* [D656   Hub.ChordRing.chord](#D656)
* [D655   Hub.ChordRing.cycle](#D655)
* [D733   Hub.ChordRing.eightAppend_cover](#D733)
* [D732   Hub.ChordRing.eightAppendBody](#D732)
* [D742   Hub.ChordRing.eightCell](#D742)
* [D741   Hub.ChordRing.eightEmbed](#D741)
* [D719   Hub.ChordRing.eightGrow](#D719)
* [D720   Hub.ChordRing.eightGrowResponse](#D720)
* [D736   Hub.ChordRing.eightRead_bound](#D736)
* [D735   Hub.ChordRing.eightReadProjection](#D735)
* [D737   Hub.ChordRing.eightResponse_iff](#D737)
* [D669   Hub.ChordRing.l](#D669)
* [D518   Hub.ChordRing.n](#D518)
* [D521   Hub.ChordRing.physical](#D521)
* [D744   Hub.ChordRing.pos](#D744)
* [D404   Hub.ChordRing.r](#D404)
* [D657   Hub.ChordRing.redirect](#D657)
* [D087   Hub.Code](#D087)
* [D714   Hub.Compact.base](#D714)
* [D718   Hub.Compact.cuts_writer](#D718)
* [D740   Hub.Compact.physical](#D740)
* [D729   Hub.Compact.project](#D729)
* [D715   Hub.Compact.response](#D715)
* [D728   Hub.Compact.wires](#D728)
* [D407   Hub.CompactChain.build](#D407)
* [D671   Hub.CompactChain.start](#D671)
* [D746   Hub.Eight.pick](#D746)
* [D743   Hub.Eight.wires](#D743)
* [D216   Hub.Family](#D216)
* [D219   Hub.Family.initial](#D219)
* [D103   Hub.Family.input](#D103)
* [D220   Hub.Family.valid](#D220)
* [D218   Hub.Family.wires](#D218)
* [D187   Hub.Layout](#D187)
* [D191   Hub.Layout.attach](#D191)
* [D327   Hub.Layout.core](#D327)
* [D192   Hub.Layout.CoreJoined](#D192)
* [D328   Hub.Layout.CoreRespects](#D328)
* [D225   Hub.Layout.M](#D225)
* [D190   Hub.Layout.MatchingExcept](#D190)
* [D493   Hub.Layout.mate](#D493)
* [D188   Hub.Layout.ports](#D188)
* [D492   Hub.Layout.tie](#D492)
* [D109   Hub.Layout.Tour](#D109)
* [D519   Hub.Marks](#D519)
* [D523   Hub.Marks.bit](#D523)
* [D547   Hub.Marks.link](#D547)
* [D113   Hub.Move](#D113)
* [D549   Hub.Move.atRing](#D549)
* [D548   Hub.Move.bits](#D548)
* [D233   Hub.Move.Free](#D233)
* [D235   Hub.Move.label](#D235)
* [D391   Hub.Move.marks](#D391)
* [D118   Hub.Move.ring](#D118)
* [D239   Hub.Move.slot](#D239)
* [D116   Hub.Move.Valid](#D116)
* [D251   Hub.Move.write](#D251)
* [D326   Hub.neighborhood](#D326)
* [D546   Hub.Paired.port](#D546)
* [D403   Hub.positive](#D403)
* [D555   Hub.ReadChain.signals](#D555)
* [D651   Hub.Report](#D651)
* [D556   Hub.ResponseSpec](#D556)
* [D745   Hub.ResponseSpec.project](#D745)
* [D734   Hub.ResponseSpec.target](#D734)
* [D372   Hub.Shape](#D372)
* [D381   Hub.Shape.board](#D381)
* [D536   Hub.Shape.bound](#D536)
* [D373   Hub.Shape.children](#D373)
* [D538   Hub.Shape.even](#D538)
* [D537   Hub.Shape.long](#D537)
* [D535   Hub.Shape.odd](#D535)
* [D374   Hub.Shape.size](#D374)
* [D534   Hub.Shape.slots](#D534)
* [D406   Hub.SmallChain](#D406)
* [D255   Hub.SmallChain.exterior](#D255)
* [D672   Hub.SmallChain.push](#D672)
* [D721   Hub.SmallChain.response](#D721)
* [D355   Hub.SmallChain.ring](#D355)
* [D091   Hub.state](#D091)
* [D093   Hub.State](#D093)
* [D121   Hub.State.missing](#D121)
* [D189   Hub.State.port](#D189)
* [D088   Hub.State.Valid](#D088)
* [D432   Hub.tourGraph](#D432)
* [D226   Hub.Uses](#D226)
* [D661   Hub.Walk.other](#D661)
* [D660   Hub.Walk.step](#D660)
* [D530   Hub.Walk.traverse](#D530)
* [D394   Hub.Window](#D394)
* [D722   Hub.Window.add](#D722)
* [D395   Hub.Window.allows](#D395)
* [D738   Hub.Window.close](#D738)
* [D558   Hub.Window.Cuts](#D558)
* [D747   Hub.Window.input](#D747)
* [D670   Hub.Window.Joined](#D670)
* [D739   Hub.Window.output](#D739)
* [D402   Hub.Window.port](#D402)
* [D557   Hub.Window.Ready](#D557)
* [D405   Hub.Window.width](#D405)
* [D193   Hub.Wiring](#D193)
* [D198   Hub.Wiring.attach](#D198)
* [D279   Hub.Wiring.decode](#D279)
* [D662   Hub.Wiring.droppedGraph](#D662)
* [D329   Hub.Wiring.expanded](#D329)
* [D195   Hub.Wiring.G](#D195)
* [D330   Hub.Wiring.h](#D330)
* [D199   Hub.Wiring.hub_neighbors](#D199)
* [D217   Hub.Wiring.input](#D217)
* [D089   Hub.Wiring.layout](#D089)
* [D194   Hub.Wiring.marked](#D194)
* [D197   Hub.Wiring.mate](#D197)
* [D364   Hub.Wiring.odd](#D364)
* [D363   Hub.Wiring.order](#D363)
* [D196   Hub.Wiring.P](#D196)
* [D331   Hub.Wiring.s](#D331)
* [D531   Hub.Wiring.selectedGraph](#D531)
* [D034   Instance](#D034)
* [D052   IsTour](#D052)
* [D579   joint](#D579)
* [D290   key](#D290)
* [D167   knownKey](#D167)
* [D207   Layout](#D207)
* [D211   Layout.bijection](#D211)
* [D222   Layout.compiler](#D222)
* [D096   Layout.markedEdges](#D096)
* [D369   Layout.phases](#D369)
* [D368   Layout.place](#D368)
* [D360   Layout.readTour](#D360)
* [D359   Layout.tour](#D359)
* [D110   Layout.wires](#D110)
* [D491   leaf](#D491)
* [D145   LeftNet](#D145)
* [D269   leftOut](#D269)
* [D268   leftSize](#D268)
* [D001   list_corollary](#D001)
* [D036   ListAnswer](#D036)
* [D589   mask](#D589)
* [D241   Network.Color](#D241)
* [D470   Network.Constant](#D470)
* [D247   Network.ends](#D247)
* [D243   Network.Respects](#D243)
* [D248   Network.Wires](#D248)
* [D045   Networks](#D045)
* [D323   Networks.left](#D323)
* [D282   Networks.right](#D282)
* [D174   nonemptySpan](#D174)
* [D488   Obj](#D488)
* [D305   OddPath.FitsPath](#D305)
* [D469   OddPath.leg](#D469)
* [D081   OddPath.omitEdge](#D081)
* [D306   OddPath.Physical](#D306)
* [D552   OddPath.Rest](#D552)
* [D468   OddPath.Routed](#D468)
* [D466   OddPath.Site](#D466)
* [D172   OddPath.Success](#D172)
* [D078   OddPath.T](#D078)
* [D467   OddPath.wires](#D467)
* [D486   opt1](#D486)
* [D487   opt2](#D487)
* [D013   otherPathHard](#D013)
* [D075   OtherPathTape](#D075)
* [D426   outL](#D426)
* [D428   outR](#D428)
* [D683   Pairing.Block.encLit](#D683)
* [D419   Pairing.Block.Lit](#D419)
* [D613   Pairing.Block.neg](#D613)
* [D509   Pairing.Block.read](#D509)
* [D500   Pairing.compress](#D500)
* [D711   Pairing.contract](#D711)
* [D494   Pairing.Detached](#D494)
* [D700   Pairing.inverse](#D700)
* [D351   Pairing.Layout](#D351)
* [D085   Pairing.Net.bits](#D085)
* [D422   Pairing.Net.Data](#D422)
* [D423   Pairing.Net.encData](#D423)
* [D682   Pairing.Net.encGate](#D682)
* [D574   Pairing.Net.encGates](#D574)
* [D575   Pairing.Net.encLits](#D575)
* [D443   Pairing.Net.Gate](#D443)
* [D577   Pairing.Net.Holds](#D577)
* [D684   Pairing.Net.Inputs](#D684)
* [D573   Pairing.Net.names](#D573)
* [D576   Pairing.Net.Ordered](#D576)
* [D424   Pairing.Net.Realizes](#D424)
* [D267   Pairing.Net.Uniform](#D267)
* [D695   Pairing.Net.Uniform.D](#D695)
* [D322   Pairing.Net.Uniform.extend](#D322)
* [D281   Pairing.Net.Uniform.k](#D281)
* [D184   Pairing.Net.window](#D184)
* [D471   Pairing.partner](#D471)
* [D648   Pairing.Passes](#D648)
* [D173   Pairing.pin](#D173)
* [D176   Pairing.pins](#D176)
* [D615   Pairing.Record.field](#D615)
* [D472   Pairing.removeAt](#D472)
* [D701   Pairing.Schedule.base](#D701)
* [D704   Pairing.Schedule.center](#D704)
* [D179   Pairing.Schedule.compile](#D179)
* [D627   Pairing.Schedule.fromLabel](#D627)
* [D698   Pairing.Schedule.left](#D698)
* [D633   Pairing.Schedule.link](#D633)
* [D598   Pairing.Schedule.localName](#D598)
* [D312   Pairing.Schedule.Op](#D312)
* [D629   Pairing.Schedule.plain](#D629)
* [D313   Pairing.Schedule.push](#D313)
* [D477   Pairing.Schedule.resolve](#D477)
* [D632   Pairing.Schedule.retreat](#D632)
* [D697   Pairing.Schedule.right](#D697)
* [D630   Pairing.Schedule.route](#D630)
* [D696   Pairing.Schedule.Routes](#D696)
* [D311   Pairing.Schedule.Script](#D311)
* [D076   Pairing.Schedule.Setting](#D076)
* [D703   Pairing.Schedule.side](#D703)
* [D628   Pairing.Schedule.toLabel](#D628)
* [D478   Pairing.Schedule.visit](#D478)
* [D591   Pairing.Script.cold](#D591)
* [D592   Pairing.Script.hot](#D592)
* [D564   Pairing.signal](#D564)
* [D644   Pairing.splice](#D644)
* [D177   Pairing.stateAt](#D177)
* [D308   Pairing.step](#D308)
* [D175   Pairing.target](#D175)
* [D702   Pairing.undo](#D702)
* [D079   Pairing.Wire](#D079)
* [D240   Pairing.Wiring](#D240)
* [D245   Pairing.Within](#D245)
* [D014   path_exact](#D014)
* [D077   PathOK](#D077)
* [D166   PathTape](#D166)
* [D490   peel](#D490)
* [D026   Plain.bound](#D026)
* [D130   Plain.check](#D130)
* [D025   Plain.check_iff](#D025)
* [D260   Plain.D](#D260)
* [D261   Plain.test](#D261)
* [D484   Point](#D484)
* [D129   PPAHardnessGoal](#D129)
* [D181   publicSource](#D181)
* [D182   publicTarget](#D182)
* [D580   readL](#D580)
* [D585   readR](#D585)
* [D365   Realization](#D365)
* [D367   Realization.emit](#D367)
* [D221   Realization.family](#D221)
* [D278   Realization.read](#D278)
* [D366   Realization.wires](#D366)
* [D146   RightNet](#D146)
* [D271   rightOut](#D271)
* [D270   rightSize](#D270)
* [D663   Ring.alt](#D663)
* [D664   Ring.forced](#D664)
* [D727   Ring.TwoGaps](#D727)
* [D067   Rotate.A](#D067)
* [D021   Rotate.A_cost](#D021)
* [D011   Rotate.answer](#D011)
* [D068   Rotate.B](#D068)
* [D022   Rotate.B_cost](#D022)
* [D031   Rotate.canonical](#D031)
* [D289   Rotate.center](#D289)
* [D072   Rotate.closes](#D072)
* [D128   Rotate.encInput](#D128)
* [D163   Rotate.flip](#D163)
* [D137   Rotate.G](#D137)
* [D287   Rotate.guard](#D287)
* [D165   Rotate.last](#D165)
* [D134   Rotate.legal](#D134)
* [D161   Rotate.m](#D161)
* [D265   Rotate.mate](#D265)
* [D135   Rotate.name](#D135)
* [D030   Rotate.odd_iff](#D030)
* [D164   Rotate.origin](#D164)
* [D136   Rotate.pair](#D136)
* [D012   Rotate.parity](#D012)
* [D070   Rotate.Path](#D070)
* [D071   Rotate.pivots](#D071)
* [D133   Rotate.Port](#D133)
* [D138   Rotate.Q](#D138)
* [D264   Rotate.raw](#D264)
* [D069   Rotate.read](#D069)
* [D010   Rotate.reduction](#D010)
* [D162   Rotate.step](#D162)
* [D435   Rotate.test](#D435)
* [D008   Rotate.to_circuit_leaf](#D008)
* [D288   Rotate.turn](#D288)
* [D066   Rotate.width](#D066)
* [D643   second](#D643)
* [D473   SelectorBlock.Interval.far](#D473)
* [D479   SelectorBlock.Interval.shift](#D479)
* [D646   SelectorBlock.new](#D646)
* [D647   SelectorBlock.old](#D647)
* [D625   Slots.addr](#D625)
* [D707   Slots.backJob](#D707)
* [D445   Slots.blanker](#D445)
* [D293   Slots.build](#D293)
* [D609   Slots.C](#D609)
* [D600   Slots.Cell](#D600)
* [D610   Slots.cells](#D610)
* [D309   Slots.chunk](#D309)
* [D080   Slots.commands](#D080)
* [D178   Slots.data](#D178)
* [D706   Slots.drop](#D706)
* [D180   Slots.framed](#D180)
* [D635   Slots.gateJob](#D635)
* [D315   Slots.indexed](#D315)
* [D450   Slots.initList](#D450)
* [D169   Slots.input](#D169)
* [D481   Slots.Job](#D481)
* [D601   Slots.keys](#D601)
* [D607   Slots.L](#D607)
* [D474   Slots.left](#D474)
* [D705   Slots.load](#D705)
* [D475   Slots.localData](#D475)
* [D694   Slots.localState](#D694)
* [D596   Slots.mainKey](#D596)
* [D294   Slots.modes](#D294)
* [D446   Slots.Modes](#D446)
* [D449   Slots.modesOf](#D449)
* [D291   Slots.Node](#D291)
* [D605   Slots.off](#D605)
* [D608   Slots.on](#D608)
* [D634   Slots.pFront](#D634)
* [D448   Slots.piece](#D448)
* [D693   Slots.place](#D693)
* [D447   Slots.pool](#D447)
* [D603   Slots.pre](#D603)
* [D482   Slots.program](#D482)
* [D636   Slots.pSwitch](#D636)
* [D476   Slots.resolve](#D476)
* [D637   Slots.reverseJobs](#D637)
* [D673   Slots.right](#D673)
* [D168   Slots.span](#D168)
* [D599   Slots.stored](#D599)
* [D292   Slots.table](#D292)
* [D638   Slots.turn](#D638)
* [D606   Slots.V](#D606)
* [D444   Slots.writer](#D444)
* [D602   Slots.X](#D602)
* [D604   Slots.Y](#D604)
* [D597   Slots.zeroKey](#D597)
* [D040   SMITH_odd](#D040)
* [D023   SMITH_odd_mem_PPA](#D023)
* [D002   SMITH_odd_ppaComplete](#D002)
* [D284   SmithReduction.adjacent](#D284)
* [D064   SmithReduction.another](#D064)
* [D153   SmithReduction.Code](#D153)
* [D156   SmithReduction.degree](#D156)
* [D159   SmithReduction.edges](#D159)
* [D155   SmithReduction.encodeCode](#D155)
* [D059   SmithReduction.encodeInput](#D059)
* [D283   SmithReduction.encodeOp](#D283)
* [D060   SmithReduction.encodeOutput](#D060)
* [D157   SmithReduction.graph](#D157)
* [D062   SmithReduction.GraphData](#D062)
* [D056   SmithReduction.Input](#D056)
* [D160   SmithReduction.isLeaf](#D160)
* [D006   SmithReduction.leaf_to_odd_smith](#D006)
* [D285   SmithReduction.left](#D285)
* [D057   SmithReduction.Output](#D057)
* [D058   SmithReduction.PolyTime](#D058)
* [D434   SmithReduction.proposal](#D434)
* [D286   SmithReduction.right](#D286)
* [D061   SmithReduction.shape](#D061)
* [D158   SmithReduction.simple](#D158)
* [D065   SmithReduction.solves](#D065)
* [D588   SmithReduction.step](#D588)
* [D433   SmithReduction.tag](#D433)
* [D063   SmithReduction.tour](#D063)
* [D154   SmithReduction.unary](#D154)
* [D451   Steps.Armed](#D451)
* [D341   Steps.away](#D341)
* [D343   Steps.back](#D343)
* [D439   Steps.beginX](#D439)
* [D303   Steps.cc](#D303)
* [D202   Steps.Center](#D202)
* [D345   Steps.Center.guard](#D345)
* [D347   Steps.Center.main](#D347)
* [D461   Steps.Center.rev](#D461)
* [D204   Steps.Center.target](#D204)
* [D440   Steps.check](#D440)
* [D438   Steps.chooseY](#D438)
* [D339   Steps.cv](#D339)
* [D337   Steps.cx](#D337)
* [D338   Steps.cy](#D338)
* [D507   Steps.eval](#D507)
* [D441   Steps.finishC](#D441)
* [D506   Steps.flip](#D506)
* [D336   Steps.Guard](#D336)
* [D420   Steps.inputs](#D420)
* [D462   Steps.mains](#D462)
* [D205   Steps.passes](#D205)
* [D344   Steps.ready](#D344)
* [D203   Steps.run](#D203)
* [D346   Steps.seen](#D346)
* [D310   Steps.Sel](#D310)
* [D504   Steps.source](#D504)
* [D342   Steps.undo](#D342)
* [D442   Steps.veto](#D442)
* [D454   Steps.wr](#D454)
* [D645   Steps.writeCenter](#D645)
* [D340   Steps.writes](#D340)
* [D463   Steps.zeros](#D463)
* [D455   Steps.zr](#D455)
* [D038   StrictHubs.enc](#D038)
* [D037   StrictHubs.Input](#D037)
* [D039   StrictHubs.plain](#D039)
* [D003   StrictHubs.ppaComplete](#D003)
* [D041   StrictHubs.problem](#D041)
* [D641   tag](#D641)
* [D590   Tape.A](#D590)
* [D595   Tape.D](#D595)
* [D622   Tape.DL](#D622)
* [D619   Tape.DR](#D619)
* [D299   Tape.F](#D299)
* [D456   Tape.F0](#D456)
* [D551   Tape.Fixed](#D551)
* [D304   Tape.G](#D304)
* [D464   Tape.G0](#D464)
* [D616   Tape.la](#D616)
* [D617   Tape.lb](#D617)
* [D618   Tape.lc](#D618)
* [D185   Tape.leftTape](#D185)
* [D465   Tape.LG](#D465)
* [D593   Tape.LV](#D593)
* [D086   Tape.publicTape](#D086)
* [D620   Tape.ra](#D620)
* [D621   Tape.rb](#D621)
* [D307   Tape.rename](#D307)
* [D457   Tape.RG](#D457)
* [D594   Tape.RV](#D594)
* [D049   Tape.size](#D049)
* [D151   Tape.spanR](#D151)
* [D623   Tape.stamp](#D623)
* [D280   Tape.stop](#D280)
* [D150   Tape.T](#D150)
* [D186   Tape.tailR](#D186)
* [D614   Tape.thirdGate](#D614)
* [D624   Tape.weave](#D624)
* [D503   Tape.x](#D503)
* [D505   Tape.y](#D505)
* [D689   third](#D689)
* [D055   tourEdges](#D055)
* [D357   Transport.tape](#D357)
* [D358   Transport.vertexOf](#D358)
* [F29   Turing.MultiTapeTM.ComputableInPolyTime](#F29)
* [F30   Turing.MultiTapeTM.Decoder](#F30)
* [F31   Turing.MultiTapeTM.Decoder.decode](#F31)
* [F32   Turing.MultiTapeTM.Decoder.list](#F32)
* [F33   Turing.MultiTapeTM.Decoder.nat](#F33)
* [F34   Turing.MultiTapeTM.encUnary](#F34)
* [D043   TwoHubs.enc](#D043)
* [D004   TwoHubs.ppaComplete](#D004)
* [D044   TwoHubs.Problem](#D044)
* [D042   TwoHubs.Restricted](#D042)
* [D144   TwoHubs.Shape](#D144)
* [D688   Undirected.adj](#D688)
* [D640   Undirected.Book.alive](#D640)
* [D639   Undirected.Book.edge](#D639)
* [D710   Undirected.Book.neighbor](#D710)
* [D692   Undirected.Book.port](#D692)
* [D152   Undirected.edgeInstance](#D152)
* [D074   Undirected.encKnown](#D074)
* [D320   Undirected.fstN](#D320)
* [D046   Undirected.Input](#D046)
* [D073   Undirected.Known](#D073)
* [D084   Undirected.known](#D084)
* [D082   Undirected.Name](#D082)
* [D050   Undirected.normalize](#D050)
* [D183   Undirected.oddAt](#D183)
* [D709   Undirected.rank](#D709)
* [D148   Undirected.recover](#D148)
* [D321   Undirected.sndN](#D321)
* [D277   unpack](#D277)
* [D483   validL](#D483)
* [D582   validR](#D582)
* [D437   vertex](#D437)
* [D295   Visits.Action](#D295)
* [D458   Visits.addChecks](#D458)
* [D421   Visits.blocks](#D421)
* [D665   Visits.Code](#D665)
* [D667   Visits.code](#D667)
* [D611   Visits.cost](#D611)
* [D314   Visits.emit](#D314)
* [D452   Visits.enter](#D452)
* [D302   Visits.fire](#D302)
* [D170   Visits.free](#D170)
* [D297   Visits.front](#D297)
* [D460   Visits.inv](#D460)
* [D453   Visits.leave](#D453)
* [D480   Visits.localWord](#D480)
* [D612   Visits.marker](#D612)
* [D300   Visits.middle](#D300)
* [D459   Visits.removeChecks](#D459)
* [D301   Visits.reverse](#D301)
* [D171   Visits.script](#D171)
* [D296   Visits.target](#D296)
* [D298   Visits.writesV](#D298)
* [D141   width](#D141)