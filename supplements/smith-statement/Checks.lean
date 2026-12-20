import SmithOdd

/-!
Independent checks of the statement, outside the SmithOdd library.
Read the alternative vocabulary first, then the final statement.
There are no changes to the reduction and no new premises.
-/

open Cslib.Complexity Turing.MultiTapeTM
namespace StatementChecks

/-- Count different listed neighbors by looking directly at both orders of each pair. -/
def degree (G : Graph) (v : ℕ) : ℕ :=
  (G.vertices.toFinset.filter fun w =>
    v ≠ w ∧ ((v,w) ∈ G.edges ∨ (w,v) ∈ G.edges)).card

/-- Read the edge list explicitly and append the first entry to close the walk. -/
def cycleList (G : Graph) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ 3 ≤ p.length ∧
  (p ++ p.take 1).IsChain (fun v w => v ≠ w ∧ ((v,w) ∈ G.edges ∨ (w,v) ∈ G.edges))

/-- A cyclic pair is visible at the front after a shift, in either direction. -/
def adjacentIn (p : List ℕ) (v w : ℕ) : Prop :=
  ∃ a b t, p.IsRotated (a :: b :: t) ∧
    ((v = a ∧ w = b) ∨ (v = b ∧ w = a))

/-- Some unordered pair occurs in exactly one of the two lists. -/
def different (p q : List ℕ) : Prop :=
  ∃ v w, ¬ (adjacentIn p v w ↔ adjacentIn q v w)

/-- The two distinguished vertices are existential choices among the declared labels. -/
def pairShape (G : Graph) : Prop :=
  ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, u ≠ v ∧
    ((u,v) ∈ G.edges ∨ (v,u) ∈ G.edges) ∧ degree G u = degree G v ∧
    ∀ x ∈ G.vertices, x ≠ u → x ≠ v → degree G x = 3

theorem degree_eq (G : Graph) {v : ℕ} (h : v ∈ G.vertices) :
    degree G v = G.induced.degree ⟨v,h⟩ := by
  rw [← SmithOdd.Hub.neighborhood_degree G h]
  unfold degree
  congr 1
  ext w
  simp [SmithOdd.Hub.mem_neighborhood,Graph.toSimpleGraph_adj]

theorem odd_iff (G : Graph) :
    SmithOdd.AllOdd G ↔ ∀ v ∈ G.vertices, Odd (degree G v) := by
  constructor
  · intro h v hv
    rw [degree_eq G hv]
    exact h ⟨v,hv⟩
  · rintro h ⟨v,hv⟩
    rw [← degree_eq G hv]
    exact h v hv

theorem shape_iff (G : Graph) :
    SmithOdd.TwoHubs.Shape G ↔ pairShape G := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,ha,he,hc⟩
    obtain ⟨hne,hedge⟩ := Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp ha)
    refine ⟨u,hu,v,hv,hne,hedge,?_,?_⟩
    · rw [degree_eq G hu,degree_eq G hv]
      exact he
    · intro x hx hxu hxv
      rw [degree_eq G hx]
      exact hc ⟨x,hx⟩ (Subtype.coe_ne_coe.mp hxu) (Subtype.coe_ne_coe.mp hxv)
  · rintro ⟨u,hu,v,hv,hne,hedge,he,hc⟩
    refine ⟨⟨u,hu⟩,⟨v,hv⟩,Graph.induced_adj.mpr
      (Graph.toSimpleGraph_adj.mpr ⟨hne,hedge⟩),?_,?_⟩
    · rwa [← degree_eq G hu,← degree_eq G hv]
    · rintro ⟨x,hx⟩ hxu hxv
      rw [← degree_eq G hx]
      exact hc x hx (Subtype.coe_ne_coe.mpr hxu) (Subtype.coe_ne_coe.mpr hxv)

theorem tour_iff (G : Graph) (p : List ℕ) :
    SmithOdd.IsTour G p ↔ cycleList G p := by
  have h : G.toSimpleGraph.Adj =
      (fun v w => v ≠ w ∧ ((v,w) ∈ G.edges ∨ (w,v) ∈ G.edges)) := by
    funext v w
    exact propext Graph.toSimpleGraph_adj
  cases p with
  | nil => simp [SmithOdd.IsTour,cycleList]
  | cons a l => simp only [SmithOdd.IsTour,cycleList,Cycle.chain_coe_cons,h,
      List.take_succ_cons,List.take_zero,List.cons_append]

theorem edge_iff (p : List ℕ) (hp : 2 ≤ p.length) (v w : ℕ) :
    s(v,w) ∈ SmithOdd.tourEdges p ↔ adjacentIn p v w := by
  constructor
  · intro h
    obtain ⟨a,b,t,hr,he⟩ := SmithOdd.Cut.edge_start hp h
    exact ⟨a,b,t,hr,Sym2.eq_iff.mp he⟩
  · rintro ⟨a,b,t,hr,he⟩
    rw [Sym2.eq_iff.mpr he]
    exact SmithOdd.Cut.start_edge hr

theorem different_iff {p q : List ℕ} (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) :
    SmithOdd.tourEdges p ≠ SmithOdd.tourEdges q ↔ different p q := by
  constructor
  · intro hn
    by_contra h
    apply hn
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [edge_iff _ hp, edge_iff _ hq]
      exact Classical.byContradiction (fun hn' => h ⟨v,w,hn'⟩)
  · rintro ⟨v,w,h⟩ he
    apply h
    rw [← edge_iff _ hp, ← edge_iff _ hq, he]

theorem answer_iff (x : SmithOdd.Instance) (p : List ℕ) :
    SmithOdd.Another x p ↔ cycleList x.val.1 p ∧ different p x.val.2 := by
  rw [SmithOdd.Another, tour_iff]
  apply and_congr_right
  intro hp
  exact different_iff (Nat.le_trans (by decide : 2 ≤ 3) hp.2.2.1)
    (Nat.le_trans (by decide : 2 ≤ 3) x.property.2.2.2.1)

theorem reversal (p : List ℕ) :
    SmithOdd.tourEdges p.reverse = SmithOdd.tourEdges p := by
  have same (l : List ℕ) (P : Sym2 ℕ → Prop) :
      (∀ e ∈ SmithOdd.tourEdges l.reverse, P e) ↔
      (∀ e ∈ SmithOdd.tourEdges l, P e) := by
    cases l with
    | nil => rfl
    | cons a t =>
      rw [List.reverse_cons, SmithOdd.Cut.edges_rotated
        (List.isRotated_append (l := t.reverse) (l' := [a]))]
      rw [SmithOdd.Cut.all_edges_iff, SmithOdd.Cut.all_edges_iff]
      change (↑(a :: t.reverse) : Cycle ℕ).Chain _ ↔ _
      rw [Cycle.chain_coe_cons, Cycle.chain_coe_cons]
      have e : a :: (t.reverse ++ [a]) = (a :: (t ++ [a])).reverse := by simp
      rw [e,List.isChain_reverse]
      exact ⟨fun h => h.imp (fun _ _ hab => by rwa [Sym2.eq_swap]),
        fun h => h.imp (fun _ _ hab => by rwa [Sym2.eq_swap])⟩
  apply Finset.Subset.antisymm
  · exact (same p (· ∈ SmithOdd.tourEdges p)).mpr (fun _ h => h)
  · exact (same p (· ∈ SmithOdd.tourEdges p.reverse)).mp (fun _ h => h)

/-- At most two distinct, confirmed neighbors can occur. Handle duplicates explicitly. -/
theorem unique_iff (N M : (ℕ × CircuitCode × CircuitCode) × List Bool → List Bool)
    (a : ℕ × CircuitCode × CircuitCode) (u : List Bool) :
    hasOddDegree N M a u = true ↔ ∃! v, undirectedEdge N M a u v = true := by
  let x := N (a,u)
  let y := M (a,u)
  have cover : ∀ v, undirectedEdge N M a u v = true → v = x ∨ v = y := by
    intro v hv
    exact eq_or_eq_of_undirectedEdge hv
  unfold hasOddDegree
  change (undirectedEdge N M a u x !=
    (undirectedEdge N M a u y && decide (y ≠ x))) = true ↔ _
  by_cases same : y = x
  · rw [same]
    simp
    constructor
    · intro h
      exact ⟨x,h,fun v hv => (cover v hv).elim id (fun e => e.trans same)⟩
    · rintro ⟨v,hv,_⟩
      have he := (cover v hv).elim id (fun e => e.trans same)
      rwa [← he]
  · simp only [decide_eq_true same,Bool.and_true]
    cases hx : undirectedEdge N M a u x <;> cases hy : undirectedEdge N M a u y
    · constructor
      · intro h; contradiction
      · rintro ⟨v,hv,_⟩
        rcases cover v hv with rfl|rfl <;> simp_all
    · refine ⟨fun _ => ⟨y,hy,?_⟩,fun _ => rfl⟩
      intro v hv
      exact (cover v hv).resolve_left (fun e => by rw [e,hx] at hv; contradiction)
    · refine ⟨fun _ => ⟨x,hx,?_⟩,fun _ => rfl⟩
      intro v hv
      exact (cover v hv).resolve_right (fun e => by rw [e,hy] at hv; contradiction)
    · constructor
      · intro h; contradiction
      · rintro ⟨v,_,hu⟩
        exact (same ((hu y hy).trans (hu x hx).symm)).elim

abbrev Data := ℕ × CircuitCode × CircuitCode
def first (z : Data × List Bool) := evalCircuitCode z.1.1 z.1.2.1 z.2
def second (z : Data × List Bool) := evalCircuitCode z.1.1 z.1.2.2 z.2

/-- One distinct mutual neighbor, no loops. The proposals always have width a.1. -/
def oneNeighbor (a : Data) (u : List Bool) : Prop :=
  ∃! v, u ≠ v ∧ (first (a,u) = v ∨ second (a,u) = v) ∧
    (first (a,v) = u ∨ second (a,v) = u)

def answer (a : Data) (u : List Bool) : Prop :=
  u.length = a.1 ∧
    ((u = List.replicate a.1 false ∧ ¬ oneNeighbor a u) ∨
     (u ≠ List.replicate a.1 false ∧ oneNeighbor a u))

theorem leaf_iff (a : Data) (u : List Bool) : Leaf a u ↔ answer a u := by
  have ho : hasOddDegree first second a u = true ↔ oneNeighbor a u := by
    rw [unique_iff]
    simp only [undirectedEdge,decide_eq_true_eq,oneNeighbor]
  change u.length = a.1 ∧
    (hasOddDegree first second a u == decide (u ≠ List.replicate a.1 false)) = true ↔ _
  unfold answer
  rw [← ho]
  by_cases h : u = List.replicate a.1 false <;> simp [h]

/-- A relabeling of the complete theorem using only raw graph and circuit data. -/
theorem explicit_statement :
    ∃ (make : Data → Graph × List ℕ) (readBack : Data × List ℕ → List Bool),
      ComputableInPolyTime make encLeaf (encProd encGraph (encList encNat)) ∧
      ComputableInPolyTime readBack (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, (∀ v ∈ (make a).1.vertices, Odd (degree (make a).1 v)) ∧
        cycleList (make a).1 (make a).2 ∧ pairShape (make a).1) ∧
      (∀ a, ∃ p, cycleList (make a).1 p ∧ different p (make a).2) ∧
      (∀ a p, cycleList (make a).1 p → different p (make a).2 →
        answer a (readBack (a,p))) := by
  obtain ⟨b,d,hb,hd,hs,he,h⟩ := SmithOdd.TwoHubs.all_instances_and_all_tours
  refine ⟨fun a => (b a).val,d,hb.of_enc_eq (fun _ => rfl),hd,?_,?_,?_⟩
  · exact fun a => ⟨(odd_iff _).mp (b a).property.1,
      (tour_iff _ _).mp (b a).property.2,(shape_iff _).mp (hs a)⟩
  · intro a
    obtain ⟨p,hp⟩ := he a
    exact ⟨p,(answer_iff _ _).mp hp⟩
  · intro a p ht hn
    have ha := (answer_iff (b a) p).mpr ⟨ht,hn⟩
    exact (leaf_iff _ _).mp (h a p ha.1 ha.2)

/-- Either witness convention represents exactly the same alternatives. -/
theorem witnesses (x : SmithOdd.Instance) :
    ((∃ w, SmithOdd.SMITH_odd x w) ↔ ∃ p, cycleList x.val.1 p ∧ different p x.val.2) ∧
    ((∃ w, SmithOdd.ListAnswer x w) ↔ ∃ p, cycleList x.val.1 p ∧ different p x.val.2) := by
  constructor
  · exact (SmithOdd.hasWitness_iff x).trans (exists_congr (answer_iff x))
  · constructor
    · rintro ⟨_,p,hp,_⟩
      exact ⟨p,(answer_iff x p).mp hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨_,p,(answer_iff x p).mpr hp,rfl⟩

/-- Protect against drift between the guide and all four abstract theorem types. -/
example : SearchHard @PPA SmithOdd.encSMITH SmithOdd.SMITH_odd :=
  SmithOdd.SMITH_odd_ppaHard
example : SearchHard @PPA SmithOdd.encSMITH SmithOdd.ListAnswer :=
  SmithOdd.SMITH_odd_list_ppaHard
example : SearchHard @PPA SmithOdd.TwoHubs.enc (fun x => SmithOdd.SMITH_odd x.val) :=
  SmithOdd.TwoHubs.ppaHard
example : SearchHard @PPA SmithOdd.TwoHubs.enc (fun x => SmithOdd.ListAnswer x.val) :=
  SmithOdd.TwoHubs.list_ppaHard

open SmithOdd in
theorem lists_exact (x : Instance) (p : List ℕ) :
    ListAnswer x (Double.encTour p) ↔ Another x p := by
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [Double.encTour.injective he]
  · exact fun h => ⟨p,h,rfl⟩

section Encodings
open SmithOdd Cslib.Encoding

-- B1 with the two obligations of a search reduction spelled out.
theorem hardness_iff : PPAHardnessGoal ↔
    ∀ {X : Type} (e : X ↪ List Bool) (R : X → List Bool → Prop), R ∈ PPA e →
      ∃ (f : X → Instance) (g : X × List Bool → List Bool),
        ComputableInPolyTime f e encSMITH ∧
        ComputableInPolyTime g (encProd e encBits) encBits ∧
        (∀ a, (∃ v, R a v) → ∃ w, SMITH_odd (f a) w) ∧
        (∀ a w, SMITH_odd (f a) w → R a (g (a,w))) := Iff.rfl

-- A3, A9, B3 and B7. Each data bit gets a prefix. The frame ends with false.
def frame (w : List Bool) : List Bool :=
  w.flatMap (fun b => [true,b]) ++ [false]

theorem list_bits (p : List ℕ) :
    Double.encTour p = p.flatMap (fun n => frame n.bits) := rfl

theorem raw_bits (G : Graph) (q : List ℕ) :
    encRaw (G,q) = frame (encGraph G) ++ q.flatMap (fun n => frame n.bits) := rfl

theorem input_bits (x : Instance) : encSMITH x = encRaw x.val := rfl
theorem restricted_bits (x : TwoHubs.Restricted) : TwoHubs.enc x = encSMITH x.val := rfl

-- B2 and B4. No extra answer condition comes from the restricted domain.
example : TwoHubs.Restricted = {x : Instance // TwoHubs.Shape x.val.1} := rfl
theorem restricted_iff (x : TwoHubs.Restricted) (w : List Bool) :
    TwoHubs.Problem x w ↔ SMITH_odd x.val w := Iff.rfl

-- B5 and B6 directly in terms of labels, edge pairs and bits.
theorem list_iff (x : Instance) (w : List Bool) :
    ListAnswer x w ↔ ∃ p, (cycleList x.val.1 p ∧ different p x.val.2) ∧
      w = p.flatMap (fun n => frame n.bits) := by
  unfold ListAnswer
  simp only [answer_iff,list_bits]

def byCounts (V : List ℕ) (w : List Bool) : List ℕ :=
  let m := V.length
  (List.range V.dedup.length).map fun i =>
    V.getD ((List.range m).countP fun j => w.getD (m * i + j) false) 0

theorem block_iff (x : Instance) (w : List Bool) :
    SMITH_odd x w ↔
      let V := x.val.1.vertices
      let p := byCounts V w
      w.length = V.length ^ 2 ∧ cycleList x.val.1 p ∧ different p x.val.2 := by
  unfold SMITH_odd
  exact and_congr_right (fun _ => answer_iff _ _)

end Encodings

/- Small examples used in the guide. -/
def K : Graph := ⟨[1,2,3,4],[(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩
def base : List ℕ := [1,2,3,4]
def alt : List ℕ := [1,2,4,3]
def misses12 : List ℕ := [1,3,2,4]

theorem cubic : ∀ v ∈ K.vertices, degree K v = 3 := by
  simp only [K,List.mem_cons,List.not_mem_nil,or_false]
  rintro v (rfl|rfl|rfl|rfl) <;> decide

theorem k4shape : SmithOdd.TwoHubs.Shape K := by
  apply (shape_iff _).mpr
  exact ⟨1,by decide,2,by decide,by decide,by decide,by decide,
         fun x hx _ _ => cubic x hx⟩

def startInstance : SmithOdd.Instance := by
  refine ⟨(K, base), (odd_iff K).mpr ?_, (tour_iff K base).mpr ?_⟩
  · intro v hv
    rw [cubic v hv]
    exact ⟨1,rfl⟩
  · simp [cycleList, K, base, List.isChain_cons_cons]

def wordA : List Bool :=
  [false,false,false,false, true,false,false,false,
   true,true,true,false, true,true,false,false]
def wordB : List Bool :=
  [false,false,false,false, false,true,false,false,
   true,true,true,false, true,true,false,false]
#guard wordA != wordB
#guard Graph.decodeVertexList K.vertices wordA == alt
#guard Graph.decodeVertexList K.vertices wordB == alt
#guard Graph.decodeVertexList [0,1,2,3,0] (List.replicate 25 true) == [0,0,0,0]
#guard SmithOdd.Double.encTour [1,2] == [true,true,false,true,false,true,true,false]
#guard SmithOdd.tourEdges base == SmithOdd.tourEdges [2,3,4,1]
#guard SmithOdd.tourEdges base == SmithOdd.tourEdges [1,4,3,2]
#guard SmithOdd.tourEdges base != SmithOdd.tourEdges alt
#guard SmithOdd.tourEdges base != SmithOdd.tourEdges misses12
#guard SmithOdd.tourEdges ([] : List ℕ) == ∅
#guard SmithOdd.tourEdges [1] == {s(1,1)}
#guard SmithOdd.Double.encTour alt ==
  [true,true,false, true,false,true,true,false,
   true,false,true,false,true,true,false, true,true,true,true,false]

-- Accepted blocks still decode to the same tour with a trailing bit, but fail the size test.
#guard Graph.decodeVertexList K.vertices (wordA ++ [false]) == alt
#guard !(SmithOdd.verify (startInstance,wordA ++ [false]))
#guard !(SmithOdd.verify (startInstance,List.replicate 16 false))

def noisy : Graph := ⟨[1,1,2],[(1,2),(2,1),(1,1),(1,9)]⟩
#guard degree noisy 1 == 1 && degree noisy 2 == 1

example : SmithOdd.AllOdd noisy := by
  apply (odd_iff noisy).mpr
  simp only [noisy,List.mem_cons,List.not_mem_nil,or_false]
  rintro v (rfl|rfl|rfl) <;> exact ⟨0,by decide⟩

-- The endpoints of a path need a closing edge. A repeated start is also illegal.
def path4 : Graph := ⟨[1,2,3,4], [(1,2),(2,3),(3,4)]⟩
example : ¬ SmithOdd.IsTour path4 base := by
  rw [tour_iff]
  simp [cycleList,path4,base,List.isChain_cons_cons]
example : ¬ SmithOdd.IsTour K [1,2,3,4,1] := by
  intro h
  have hd := h.1
  simp at hd

example : ¬ SmithOdd.ListAnswer startInstance (SmithOdd.Double.encTour [1,4,3,2]) := by
  rw [lists_exact]
  intro h
  apply h.2
  change SmithOdd.tourEdges [1,4,3,2] = SmithOdd.tourEdges base
  decide

example : SmithOdd.SMITH_odd startInstance wordA ∧ SmithOdd.SMITH_odd startInstance wordB := by
  constructor <;> apply (SmithOdd.verify_iff _ _).mpr <;> decide

example : SmithOdd.ListAnswer startInstance (SmithOdd.Double.encTour misses12) := by
  apply (lists_exact startInstance misses12).mpr
  refine ⟨(tour_iff K misses12).mpr ?_, ?_⟩
  · simp [cycleList,K,misses12,List.isChain_cons_cons]
    grind
  · change SmithOdd.tourEdges misses12 ≠ SmithOdd.tourEdges base
    decide

/-- Shape together with a supplied Hamiltonian cycle need not imply odd degrees. -/
def evenPair : Graph :=
  ⟨[0,1,2,3,4,5],[(0,1),(0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)]⟩
example : SmithOdd.TwoHubs.Shape evenPair ∧
    SmithOdd.IsTour evenPair [0,1,3,4,5,2] ∧ ¬ SmithOdd.AllOdd evenPair := by
  refine ⟨(shape_iff _).mpr ?_, (tour_iff _ _).mpr ?_,?_⟩
  · refine ⟨0,by decide,1,by decide,by decide,by decide,by decide,?_⟩
    simp only [evenPair,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · simp [cycleList,evenPair,List.isChain_cons_cons]
    grind
  · intro ho
    have h := (odd_iff _).mp ho 0 (by decide)
    have hd : degree evenPair 0 = 2 := by decide
    rw [hd] at h
    obtain ⟨k,hk⟩ := h
    omega

example : Leaf (0, ([], []), ([], [])) [] := by
  apply SmithOdd.Undirected.zero_solves
  rfl

-- The second circuit proposes itself. The first maps (a,b) to (true,!b).
-- Thus the only mutual edge is 10--11 and zero is isolated.
def isolatedZero : Data :=
  (2, ([(.const true, []),(.not, [1])], [2,3]), ([],[0,1]))

example : Leaf isolatedZero [false,false] ∧ Leaf isolatedZero [true,false] ∧
    Leaf isolatedZero [true,true] ∧ ¬ Leaf isolatedZero [false,true] ∧
    ¬ Leaf isolatedZero [false] := by
  simp only [Leaf,leafRel]
  decide

-- Repeating a declaration leaves the promise intact. The fifth block can be arbitrary.
def repeatVertex : Graph := ⟨[1,2,3,4,1],K.edges⟩
def repeatInstance : SmithOdd.Instance := by
  refine ⟨(repeatVertex,base), (odd_iff _).mpr ?_, (tour_iff _ _).mpr ?_⟩
  · simp only [repeatVertex,List.mem_cons,List.not_mem_nil,or_false]
    rintro v (rfl|rfl|rfl|rfl|rfl) <;> exact ⟨1,by decide⟩
  · simp [cycleList,repeatVertex,K,base,List.isChain_cons_cons]
    grind
def prefix20 : List Bool :=
  [false,false,false,false,false, true,false,false,false,false,
   true,true,true,false,false, true,true,false,false,false]

example : SmithOdd.SMITH_odd repeatInstance (prefix20 ++ List.replicate 5 true) ∧
    SmithOdd.SMITH_odd repeatInstance (prefix20 ++ List.replicate 5 false) := by
  constructor <;> apply (SmithOdd.verify_iff _ _).mpr <;> decide

#print axioms explicit_statement
#print axioms reversal
#print axioms witnesses

end StatementChecks
