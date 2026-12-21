# Source notes for the 55 citation occurrences

These notes distinguish direct checks from secondary attributions and abstract-only evidence. Numbers in square brackets are the reference numbers in this version. Page and line locations identify the manuscript, followed by the source locator.

The TeX file with the restored abstract has SHA-256 code `fb93bbad966a226d3bddc32a297e5e733c25575021fc6ddc74be8c45cd3101d8`.

### 01 · Tutte1946 · secondary only

**[31]** · p. 1 · [line 47](../../paper/smith.tex#L47)

**Source**  Thomason 1978 pp. 259 and 268, ref. 8. Deligkas et al. p. 2767. Zhong 2018 pp. 18 and 26, ref. 5.

Tutte’s original is unavailable. The attribution is fully identified via Deligkas et al., Zhong and the independent citation by Thomason.

### 02 · DeligkasEtAl2024 · supported

**[12]** · p. 1 · [line 48](../../paper/smith.tex#L48)

**Source**  Algorithmica p. 2767, first discussion of Smith, and p. 2785, ref. 26.

The 2024 authors attribute Smith’s theorem to Tutte’s publication and give the cubic edge-parity statement. The adjacent Zhong citation supplies explicit priority.

### 03 · Zhong2018 · supported

**[32]** · p. 1 · [line 48](../../paper/smith.tex#L48)

**Source**  Bull. Aust. Math. Soc. 98, p. 18, and bibliography [5] p. 26.

Zhong credits Tutte with publishing the first proof. This is secondary evidence for the claim about Tutte, and direct evidence for Zhong’s statement about priority.

### 04 · Thomason1978 · supported

**[29]** · p. 1 · [line 51](../../paper/smith.tex#L51)

**Source**  Original scan pp. 259–262. Section 1, Theorem 1.1, Corollary 1.2 and the paragraph after Corollary 1.6.

A one-edge stick specializes the lollipop graph to the stated suffix reversals. The path degree is the terminal degree less one and the number of edges back to the stick’s initial vertex. The simple all-odd case follows. Unique continuation uses cubicity.

### 05 · Krawczyk1999 · supported

**[20]** · p. 1 · [line 57](../../paper/smith.tex#L57)

**Source**  JCSS p. 642, Theorem 2.

The claim concerns selected cubic graphs of size 8n + 2 with 2ⁿ steps for the selected cycle and edge. The joint citation to Cameron matters because of the issue in Krawczyk’s proof.

### 06 · Cameron2001 · supported

**[9]** · p. 1 · [line 57](../../paper/smith.tex#L57)

**Source**  Discrete Math. pp. 69–70, 72 and 75–76.

Cameron proves the exponential walk bound for her variant and explains its application to Krawczyk’s graphs. This concerns a walk, without a lower bound for arbitrary search algorithms.

### 07 · Papadimitriou1994 · supported

**[24]** · p. 1 · [line 59](../../paper/smith.tex#L59)

**Source**  JCSS pp. 500 and 516, Theorem 9.

The problem is precisely odd-degree SMITH with a supplied Hamilton cycle and an unrestricted second cycle. Membership is explicit.

### 08 · Papadimitriou1994 · supported

**[24]** · p. 1 · [line 61](../../paper/smith.tex#L61)

**Source**  JCSS p. 530, open problem (4).

The question names SMITH and asks whether it is PPA-complete. Its definition on p. 516 has odd degrees.

### 09 · Grigni2001 · supported

**[15]** · p. 1 · [line 62](../../paper/smith.tex#L62)

**Source**  Grigni, local author copy §5, PDF p. 7, final paragraph.

Grigni identifies a natural candidate without an explicit machine in the input and spells out odd-degree SMITH.

### 10 · Smith · supported

**[1]** · p. 2 · [line 101](../../paper/smith.tex#L101)

**Source**  Earlier edition, Theorem 1 and Corollary 2 p. 1, §§6–9 and size analysis p. 28.

This earlier version proves the reduction for the same problem. Its graph-size upper bound in the tape length is quadratic. The internal chronology is supported by the two versions. This does not establish an independent priority search.

### 11 · Poljak1993 · supported

**[25]** · p. 3 · [line 162](../../paper/smith.tex#L162)

**Source**  Discrete Math. §2 p. 425, problem SHC.

Poljak supplies a cubic graph, an initial cycle and one edge of that cycle. The second cycle must also use the edge. The distinction from unrestricted search is correct.

### 12 · DeligkasEtAl2024 · supported

**[12]** · p. 3 · [line 168](../../paper/smith.tex#L168)

**Source**  Algorithmica abstract p. 2766 and introduction pp. 2767–2768.

The text now distinguishes approximating a second cycle’s length from finding a second Hamiltonian cycle by randomization given a sufficiently large minimum degree.

### 13 · Krawczyk1999 · supported

**[20]** · p. 3 · [line 173](../../paper/smith.tex#L173)

**Source**  Krawczyk p. 642, Theorem 2. Compare Cameron pp. 70 and 76.

The family yielding an exponential run is Krawczyk’s. This occurrence is appropriately followed by the qualification on the original proof.

### 14 · Cameron2001 · supported

**[9]** · p. 3 · [line 175](../../paper/smith.tex#L175)

**Source**  Cameron pp. 70, 72, 75–76, §3, especially its closing parenthesis.

Cameron identifies missing detail and challenges a claim about repetition. She proves exponential length for the planar family K(n) and states applicability to the original family. “Found a gap” is conservative.

### 15 · BrianskiSzady2021 · supported

**[7]** · p. 3 · [line 178](../../paper/smith.tex#L178)

**Source**  arXiv:1903.02515v2, abstract and p. 2, graph description and Theorem 2.

The constructed family is cubic, planar and 3-connected. The named starting cycle and edge give an exponential number of steps. This does not assert the same for all starting data.

### 16 · Zhong2018 · supported

**[32]** · p. 3 · [line 180](../../paper/smith.tex#L180)

**Source**  Theorem 1.1, printed p. 19, PDF p. 2.

There are cyclically 4-edge-connected cubic bipartite graphs of order 16(i+1) with 12(2ⁱ−1)+3 steps. The cited claim stays within Theorem 1.1. The separate algorithmic reduction of Theorem 2.1 allows multiple edges and a designated edge.

### 17 · MikkelstrupThomassen2027 · abstract only

**[23]** · p. 3 · [line 182](../../paper/smith.tex#L182)

**Source**  Authors’ abstract in DTU Research Database, DOI 10.1016/j.disc.2026.115580, and corresponding Crossref record.

The abstract explicitly gives exponential lollipop runs, cyclic edge-connectivity at least eight and arbitrarily large treewidth for the cubic bipartite family. The statement is fully covered by the abstract. The journal issue is dated April 2027. No full-text access was obtained.

### 18 · BjorklundKaskiNederlof2024 · supported

**[6]** · p. 3 · [line 184](../../paper/smith.tex#L184)

**Source**  ICALP 2024, Theorem 3, pp. 26:3 and 26:16.

All hypotheses and quantifiers match, including every starting cycle and edge, a cubic bipartite Pfaffian graph and the n-step bound.

### 19 · Grigni2001 · supported

**[15]** · p. 3 · [line 190](../../paper/smith.tex#L190)

**Source**  Grigni, author copy abstract, §1, and construction on PDF p. 4.

The PPA-complete Sperner problem is for nonorientable three-manifolds. The construction uses a Möbius strip times an interval. The paper makes no universal claim about every fixed manifold.

### 20 · AisenbergBonetBuss2020 · supported

**[2]** · p. 3 · [line 191](../../paper/smith.tex#L191)

**Source**  Aisenberg, Bonet and Buss, author copy p. 2, Theorem 1, and p. 4, Theorem 8.

Two-dimensional Tucker is PPA-complete under many-one reductions. The local incidence language is an interpretation of the proof strategy.

### 21 · BelovsEtAl2017 · supported

**[4]** · p. 3 · [line 192](../../paper/smith.tex#L192)

**Source**  arXiv:1710.08602v2, Theorem 1 pp. 5 and 20, and Theorem 13 pp. 23–24. CCC 2017 also has Theorem 1.

Both problem names and the joint completeness assertion are correct. The special circuit restriction matters and is preserved. The theorem does not itself settle unrestricted explicit Chevalley.

### 22 · FilosGoldberg · supported

**[13]** · p. 3 · [line 195](../../paper/smith.tex#L195)

**Source**  arXiv:1805.12559v2, Definition 2 p. 2 and Theorem 2.2 p. 4.

The open necklace is a sequence of beads with prescribed multiplicities and the two-thief case is PPA-complete. The implicit parity graph is an interpretation via PPA membership. The cited theorem obtains membership through a reduction.

### 23 · BeameEtAl1998 · supported

**[3]** · p. 3 · [line 198](../../paper/smith.tex#L198)

**Source**  JCSS 57 p. 8, Theorem 2, first part of proof, PDF p. 6.

Two copies at each vertex give two ports. The construction pairs copies at isolated vertices and across actual edges. At a leaf one copy is unmatched. This is distinct from the later dart involution.

### 24 · Lockhart · supported

**[22]** · p. 3 · [line 201](../../paper/smith.tex#L201)

**Source**  CSLib Frontier 7c25159, Lonely.lean lines 288–300, leafDartInv, and line 706, leafRel_searchReducible_lonelyRel.

Lockhart pairs outgoing darts at degree-two tails. The revised sentence distinguishes the present assignment of distinct colors to those darts from his involution.

### 25 · Tseitin1968 · supported

**[30]** · p. 3 · [line 206](../../paper/smith.tex#L206)

**Source**  Tseitin, 1983 translation pp. 467–468, especially Rule 2 p. 468. Russian original p. 237, PDF p. 4.

The extension rule introduces a fresh variable constrained by clauses. It applies to disjunctions of literals. The paper adapts the same idea to gate equations on signed inputs. The citation to the method is sound.

### 26 · Bennett1973 · supported

**[5]** · p. 3 · [line 208](../../paper/smith.tex#L208)

**Source**  Bennett, local Princeton transcription, abstract and Introduction, HTML lines 35–46 and 96–110.

The forward run, copying of output and backward restoration with input intact match the analogy. No claim that Bennett preserves the graph connectivity invariant is made.

### 27 · Rubinstein2016a · supported

**[27]** · p. 3 · [line 213](../../paper/smith.tex#L213)

**Source**  Rubinstein, arXiv:1405.3322, September 2016 copy, §4.1 pp. 16–17.

The first and second vertex fields are updated successively, one bit at a time, with a mode bit for the two stages. This is an appropriate comparison.

### 28 · Rubinstein2016b · supported

**[26]** · p. 3 · [line 215](../../paper/smith.tex#L215)

**Source**  Rubinstein, arXiv:1606.04550, August 2016 copy, proof of Lemma 3.3 pp. 13–14, especially p. 14.

The three encoded blocks represent the current name, the next name and the mode. Each line segment changes only one block. The draft distinguishes this from the earlier one-bit updates.

### 29 · Hajiaghayi2026 · supported

**[16]** · p. 3 · [line 219](../../paper/smith.tex#L219)

**Source**  Hexagon 2612.03067v1, §4.1 pp. 6–7 and §4.2, Table 1 and prefix tests p. 7.

The two involutions respectively pair ports or fix a spare port, and flip the port bit. One complete input and gate record is retained during each phase. The second record is written or erased one position at a time. The phase and prefix identify the route position. The draft makes a bounded, accurate comparison.

### 30 · ChevalleyLean · supported

**[17]** · p. 3 · [line 227](../../paper/smith.tex#L227)

**Source**  Hajiaghayi archive 2274d68, UL/Def/def_3_0.lean and def_4_0.lean, UL/Stmt/lem_4_1.lean lines 8 ff., S_lem_4_1.

The definitions and statement are present. A separate Proof file begins P_lem_4_1. The claim is only about the availability of definitions and a statement, so no build of that external proof was required.

### 31 · Smith · supported

**[1]** · p. 3 · [line 228](../../paper/smith.tex#L228)

**Source**  Earlier edition §3.1, Proposition 2 pp. 9–10, formal guide p. 34 and CubeCorrespondence.lean line 40.

The event sequence is turned into cube directions and a mark using a tag and clock. The earlier Lean theorem colored_cube_correspondence has target UL.S_lem_4_1 as ported to the pinned library.

### 32 · BrouwerEtAl1994 · supported

**[8]** · p. 3 · [line 231](../../paper/smith.tex#L231)

**Source**  Brouwer, Cohen, Hall and Wilbrink, p. 355, proof of Proposition 5.2, PDF p. 8.

The union of a matching and a partial matching has existing circuits and two paths. The paper singles out the unique completion creating two more circuits. The parity rule follows, as the word “implicit” indicates.

### 33 · CyganKratschNederlof2012 · supported

**[11]** · p. 3 · [line 232](../../paper/smith.tex#L232)

**Source**  arXiv:1211.1506v1, proof of Lemma 4.1, case (ii) p. 16. JACM version, same lemma, case (i) p. 12:16.

The published JACM argument in case (i) on p. 12:16 proves both the two-path and pre-existing circuit cases explicitly. This matches the new locator.

### 34 · CameronEdmonds1999 · supported

**[10]** · p. 3 · [line 234](../../paper/smith.tex#L234)

**Source**  Cameron and Edmonds p. 817, Theorems 0 and 0′ and the intervening paragraph.

Deletion of one endpoint of a designated edge changes cycles through the edge into Hamilton paths starting at the other endpoint and ending at an even vertex. Here an original odd vertex becomes even upon losing its hub edge. Reading this correspondence backwards is justified.

### 35 · KlockerEtAl2020 · supported

**[19]** · p. 3 · [line 236](../../paper/smith.tex#L236)

**Source**  Klocker, Fleischner and Raidl, AC-TR-19-007, p. 3, PDF p. 4, remark after Proposition 2.2.

The proof of the proposition itself identifies vertices. The following remark explicitly credits Leder with joining the corresponding endpoints by edges and explains preservation of all degrees. The text states that attribution correctly.

### 36 · Leder2012 · secondary only

**[21]** · p. 3 · [line 237](../../paper/smith.tex#L237)

**Source**  Klocker et al., report p. 3 and bibliography [13]. TU Wien record 20.500.12708/160080.

The catalogue confirms the 2012 diploma thesis by Fabian Rico Leder. The construction can be checked in the report’s explicit attribution. The thesis was unavailable.

### 37 · Smith · supported

**[1]** · p. 4 · [line 239](../../paper/smith.tex#L239)

**Source**  Earlier edition §2 pp. 4–5, §4 p. 10, §6 pp. 15–19, §§7–8 pp. 20–26 and §9 p. 28.

Positions 0 through 8 give nine positions. The program runs on a root ring, the boundary and duplicated guard use multiple block types, the selector’s child has 58 + 24k positions and the overall upper bound is quadratic. The two versions count reads in their respective designs.

### 38 · Schlesinger2026 · supported

**[28]** · p. 4 · [line 256](../../paper/smith.tex#L256)

**Source**  CSLib Frontier 7c25159, Completeness.lean lines 193–197, Leaf_searchComplete.

The declaration proves SearchComplete @PPA encLeaf Leaf and its use in the formalization agrees with the paper. The completeness corollary for SMITH is proved locally.

### 39 · Smith · supported

**[1]** · p. 4 · [line 257](../../paper/smith.tex#L257)

**Source**  Earlier edition p. 27 and source fa664bf, SmithOdd/DoubleTour.lean lines 62–98. New PairedTours.lean lines 17–56.

The old splice_valid proof and its graph lemmas are visible in the proof of glue_valid. The new proof allows two independent routes. It is reasonable to credit reuse of general lemmas without assigning the new hardness bound to the old theorem.

### 40 · Papadimitriou1994 · supported

**[24]** · p. 5 · [line 318](../../paper/smith.tex#L318)

**Source**  Papadimitriou §2 pp. 504–505. Compare Beame et al. §2.2 p. 5 and Figure 1 p. 6.

The historical description is now confined to the uniform neighbor framework. It agrees with the degree-two and reciprocity convention in §2.

### 41 · BeameEtAl1998 · supported

**[3]** · p. 5 · [line 320](../../paper/smith.tex#L320)

**Source**  JCSS 57 §2.2 p. 5 and Figure 1 p. 6.

This version explicitly names LEAF and accepts zero when it is not a leaf. Its bounded-length oracle encoding is separate from the fixed-width circuit convention in the next section.

### 42 · Schlesinger2026 · supported

**[28]** · p. 5 · [line 322](../../paper/smith.tex#L322)

**Source**  CSLib Frontier 7c25159, Completeness.lean lines 115–130 and 193–197. Subclasses.lean lines 314–320.

The class consists of FNP relations reducing to a uniform neighbor family. Leaf_searchComplete gives the canonical complete problem. Conversely a balanced polynomial-time verifiable relation reducing to Leaf belongs to PPA by closure.

### 43 · Schlesinger2026 · supported

**[28]** · p. 5 · [line 337](../../paper/smith.tex#L337)

**Source**  CSLib Frontier 7c25159, Subclasses.lean lines 485–486, 506–507, 548–549 and 571–573. Principles.lean lines 276–277 and 295–302. Circuit/Encoding/Evaluation.lean lines 46–60. Circuit/Boolean/EvaluationTime.lean lines 145–146.

The circuit version is explicitly attributed to CSLib Frontier. Unary width, mutual distinct proposals and malformed-index defaults agree with the code. The completeness entry includes a library link.

### 44 · Hollender2019 · supported

**[18]** · p. 5 · [line 371](../../paper/smith.tex#L371)

**Source**  arXiv:1912.03729v2, proof of Proposition 1 p. 6.

The bipartition consists of original vertex names and edge names. Each edge becomes the two edges to its endpoints. The additional isolated names in the circuit coding are irrelevant to the incidence calculation. The second subdivision, darts and local coloring are the present construction.

### 45 · GoosEtAl2020 · supported

**[14]** · p. 5 · [line 373](../../paper/smith.tex#L373)

**Source**  CCC 2020 pp. 19:35–36, Appendix A, proof of Theorem 9 part (2a).

The incidence graph for a q-uniform hypergraph has one side for vertices and the other for q-sets with the membership relation on true hyperedges. The manuscript cites the correct generalization.

### 46 · Tseitin1968 · supported

**[30]** · p. 7 · [line 468](../../paper/smith.tex#L468)

**Source**  Tseitin, Rule 2 on p. 468 of the 1983 translation and p. 237 of the Russian original.

Fresh variables are constrained by defining clauses. Uniqueness for this gate list follows by induction in topological order. The paper correctly cites the method and supplies its own gate conventions.

### 47 · CameronEdmonds1999 · supported

**[10]** · p. 9 · [line 620](../../paper/smith.tex#L620)

**Source**  Cameron and Edmonds p. 817, immediately before Theorem 0′.

The authors give the path interpretation after deleting one endpoint. The specific hole choice and ring phases are features of this construction.

### 48 · BrouwerEtAl1994 · supported

**[8]** · p. 10 · [line 739](../../paper/smith.tex#L739)

**Source**  Brouwer et al. p. 355, Proposition 5.2 proof.

The assertion cited at the end of this sentence is the unique completion closing the two paths separately. This is explicit in the proof, despite the full parity identity being implicit there.

### 49 · CyganKratschNederlof2012 · supported

**[11]** · p. 10 · [line 739](../../paper/smith.tex#L739)

**Source**  Cygan et al., arXiv v1 p. 16 case (ii), or JACM p. 12:16 case (i), Lemma 4.1 proof.

Both versions give the parity relation. The published text spells out the exact path decomposition, the two good completions and the one bad completion.

### 50 · KlockerEtAl2020 · supported

**[19]** · p. 17 · [line 1239](../../paper/smith.tex#L1239)

**Source**  Klocker et al., AC-TR-19-007 p. 3, PDF p. 4, remark after Proposition 2.2.

The edge-joining version agrees with the splice. The subsequent ordered-pair bijection is argued in this manuscript. The source concerns uniquely Hamiltonian graphs.

### 51 · Leder2012 · secondary only

**[21]** · p. 17 · [line 1239](../../paper/smith.tex#L1239)

**Source**  Same report, remark on p. 3 and ref. 13, plus TU Wien record 20.500.12708/160080.

Only the attribution through Klocker et al. is verifiable here. The wording already reflects this.

### 52 · Smith · supported

**[1]** · p. 17 · [line 1272](../../paper/smith.tex#L1272)

**Source**  Earlier edition pp. 28–29, bit-witness paragraph, Smith.tex line 1617 at fa664bf.

The text now includes both the Hamming-weight map and the return conversion, including padding and out-of-range default zero. These agree with the earlier edition.

### 53 · Thomason1978 · supported

**[29]** · p. 17 · [line 1283](../../paper/smith.tex#L1283)

**Source**  Thomason pp. 260–261, lollipop graph, Theorem 1.1 and Corollary 1.2.

The graph of paths beginning with the fixed edge and the stated endpoint degree formula are the simple-graph specialization of the source. The membership section implements the adjacency by legal pivot indices.

### 54 · Papadimitriou1994 · supported

**[24]** · p. 17 · [line 1284](../../paper/smith.tex#L1284)

**Source**  Papadimitriou pp. 500, 505 and 516. Theorem 1 and its pairing corollary, Theorem 9.

Papadimitriou supplies the local pairing method at p. 505 and the SMITH application at p. 516. The draft supplies its own middle-pivot implementation.

### 55 · Schlesinger2026 · supported

**[28]** · p. 18 · [line 1313](../../paper/smith.tex#L1313)

**Source**  CSLib Frontier 7c25159, Completeness.lean lines 49–59 and 115–130, exists_uniformCircuitCodes and leafRel_searchReducible_Leaf.

Both maps are compiled uniformly on the specified width, with polynomial-time construction of their codes. The linear and quadratic name lengths are polynomially computable in unary. The local file Membership.lean uses this conversion in Rotate.to_circuit_leaf.
