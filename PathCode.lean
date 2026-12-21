module

public import PivotCount

@[expose] public section

/-! Canonical fixed-width codes. Reserve zero for the supplied tour
and its central pivot. Other codes begin with a one. -/
namespace SmithOdd.Rotate
open Cslib.Complexity Hub

abbrev Port := List ℕ × ℕ
def legal (x : Instance) (a : Port) : Prop := Path x a.1 ∧ a.2 ∈ pivots x a.1
def origin (x : Instance) : Port := (Q x, center (pivots x (Q x)))
def m (x : Instance) := (G x).vertices.length
def width (x : Instance) := m x ^ 2 + m x + 1
def raw (x : Instance) (a : Port) : List Bool :=
  true :: (certificate (G x).vertices a.1 ++
    padBits (m x) (List.replicate a.2 true))
def name (x : Instance) (a : Port) :=
  if a = origin x then zeroVertex (width x) else raw x a
def read (x : Instance) (w : List Bool) : Port :=
  if w = zeroVertex (width x) then origin x else
    (Graph.decodeVertexList (G x).vertices (w.tail.take (m x ^ 2)),
      (w.tail.drop (m x ^ 2)).idxOf false)

def flip (a : Port) : Port := (turn a.1 a.2,a.2)
def pair (x : Instance) (a : Port) : Port := (a.1,mate (pivots x a.1) a.2)

variable {x : Instance} {p : List ℕ} {a : Port}

theorem path_length (hp : Path x p) :
    p.length = (G x).vertices.dedup.length :=
  ((List.perm_ext_iff_of_nodup hp.nodup (List.nodup_dedup _)).mpr fun v => by
    rw [List.mem_dedup]; exact hp.mem v).length_eq

/-- The argument of certificate_ok applies to every spanning ordering. -/
theorem decode_path (hp : Path x p) :
    Graph.decodeVertexList (G x).vertices (certificate (G x).vertices p) = p := by
  let V := (G x).vertices
  have hlen : p.length = V.dedup.length := path_length hp
  have hle : V.dedup.length ≤ V.length := (List.dedup_sublist V).length_le
  apply List.ext_getElem (by simp only [Graph.decodeVertexList,List.length_map,List.length_range];exact hlen.symm)
  intro a ha ha'
  have hx : V.idxOf p[a] < V.length :=
    List.idxOf_lt_length_iff.mpr ((hp.mem _).mp (List.getElem_mem _))
  have hc := countP_unaryBlocks (N := V.length ^ 2)
    (f := fun a => V.idxOf (p.getD a 0)) (a := a)
    (by simpa [List.getD_eq_getElem?_getD,ha'] using hx.le)
    (by rw [pow_two]; exact Nat.mul_le_mul le_rfl (by omega))
  change (Graph.decodeVertexList V (certificate V p))[a] = _
  simp only [Graph.decodeVertexList,List.getElem_map,List.getElem_range,certificate,hc]
  simp [List.getD_eq_getElem?_getD,ha',hx,List.getElem_idxOf]

theorem read_pivot {i n : ℕ} (h : i < n) :
    (padBits n (List.replicate i true)).idxOf false = i := by
  have e : n-i = (n-i-1)+1 := by omega
  rw [padBits,List.take_of_length_le (by simp;omega),List.length_replicate,e,zeroVertex,List.replicate_succ]
  simp [List.idxOf_append]

@[simp] theorem length_name (x : Instance) (a : Port) : (name x a).length = width x := by
  unfold name
  split
  · exact length_zeroVertex _
  simp [raw,certificate,length_unaryBlocks,width,m]

theorem read_name (h : legal x a) : read x (name x a) = a := by
  have h1 : a.2 < m x := by
    have := (pivot_iff.mp h.2).2.1
    have := path_length h.1
    have := (List.dedup_sublist (G x).vertices).length_le
    unfold m;omega
  have he : raw x a ≠ zeroVertex (width x) := by simp [raw,width,zeroVertex,List.replicate_succ]
  have hl : (certificate (G x).vertices a.1).length = m x ^ 2 := length_unaryBlocks ..
  unfold name
  split
  · rename_i e
    simp [read,e]
  · rw [read,ite_eq_right he]
    simp only [raw,List.tail_cons]
    rw [← hl,List.take_left,List.drop_left,decode_path h.1,read_pivot h1]

theorem origin_legal (x : Instance) : legal x (origin x) ∧ pair x (origin x) = origin x := by
  have hp := initial x
  have hc := (tour_iff hp).mp x.property.2
  have hs := center_spec (distinct x (Q x)) ((parity hp).mpr hc)
  exact ⟨⟨hp,hs.1⟩,Prod.ext rfl hs.2⟩

theorem flip_ok (h : legal x a) : legal x (flip a) ∧ flip (flip a) = a ∧
    flip a ≠ a ∧ pair x a ≠ flip a := by
  have hi := (pivot_iff.mp h.2).2.1
  have he := change h.1 hi
  exact ⟨move h.1 h.2,Prod.ext (invol hi) rfl,
    fun e => he (congrArg Prod.fst e),fun e => he (congrArg Prod.fst e.symm)⟩

theorem pair_ok (h : legal x a) : legal x (pair x a) ∧ pair x (pair x a) = a :=
  ⟨⟨h.1,mate_mem h.2⟩,Prod.ext rfl (mate_mate (distinct _ _) h.2)⟩

end SmithOdd.Rotate
