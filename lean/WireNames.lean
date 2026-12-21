import RingColors

/-! The core uses even numbers. Reserve 1 for the return wire. Auxiliary
program labels are 3 modulo 4 and storage labels are 1 modulo 4, above 1.
The marker's own number is available at its program-side junction. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open _root_.SmithOdd.Tape (weave rename Names)

def contact (x : ℕ) := 4*x+3
def terminal (i k : ℕ) := 4*((i+k)*(i+k)+i)+5

theorem contact_inj : Function.Injective contact := by intro i j; unfold contact; omega

theorem terminal_inj {i j k l : ℕ} (h : terminal i k = terminal j l) : i = j ∧ k = l := by
  unfold terminal at h
  have he : (i+k)*(i+k)+i = (j+l)*(j+l)+j := by omega
  have ha (a b : ℕ) (h : a < b) : a*a+a < b*b := by
    have hh := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)
    nlinarith
  rcases lt_trichotomy (i+k) (j+l) with h|h|h
  · have := ha _ _ h; omega
  · rw [h] at he; omega
  · have := ha _ _ h; omega

theorem contact_cost : ComputableInPolyTime contact encNat encNat :=
  ((ComputableInPolyTime.const 4).binary_mul' .id').binary_add' (.const 3)

theorem terminal_cost : Names encNat terminal := by
  have hi := ComputableInPolyTime.fst encNat encNat
  have hn := hi.binary_add' (ComputableInPolyTime.snd encNat encNat)
  exact ((ComputableInPolyTime.const 4).binary_mul'
    ((hn.binary_mul' hn).binary_add' hi)).binary_add' (.const 5)

def word (W P : Pairing.Wiring) (q : ℕ → ℕ) (last : ℕ) :=
  (0,1) :: (last,contact 0) ::
  weave 0 (Pairing.target P) (stateAt W P) (fun j => q (j-2)) P.length contact

variable (M : Networks) (z : Known)
def loom := word (Slots.input M z) (Slots.commands M z) ((board M z).pos 0) (frame M z).last

def rowName (i : ℕ) (u : ℕ) :=
  let C := (chain M z i).ring
  if u < C.r then terminal i u else (board M z).pos i (u-C.r)

def piece (i : ℕ) := rename (rowName M z i) (chain M z i).ring.body
def skeleton := loom M z ++ (markers M z).flatMap (piece M z)

theorem row_pin (i : ℕ) {u : ℕ} (hu : u < (chain M z i).ring.r) :
    rowName M z i u = terminal i u := ite_eq_left hu

@[simp] theorem row_pos (i k : ℕ) :
    rowName M z i ((chain M z i).ring.r + k) = (board M z).pos i k := by simp [rowName]

theorem piece_eq (i : ℕ) :
    piece M z i =
    (CompactChain.emit (terminal i) ((board M z).pos i) (extra M z (child M z i))).tail := by
  rw [← CompactChain.emit_eq _ _ _ (rowName M z i) (fun _ => row_pin M z i) (row_pos M z i)]
  rfl

theorem piece_cost : ComputableInPolyTime (fun x : Known × ℕ => piece M x.1 x.2)
    (encProd encKnown encNat) encEdgeList := by
  have ha := ComputableInPolyTime.fst encKnown encNat
  have hk := ((occurrences_cost M).comp (ha.prod (child_cost M))).unary_sub' (.const 1)
  have hx := ComputableInPolyTime.fst (encProd encKnown encNat) encNat
  have hi := ComputableInPolyTime.snd (encProd encKnown encNat) encNat
  simp_rw [piece_eq]
  apply (listTail Hub.encPair).comp
  exact CompactChain.emit_poly (terminal_cost.comp (hx.snd'.prod hi))
    ((shape_cost M).sized.pos hx.fst' hx.snd' hi) hk

theorem word_cost {W P : Known → Pairing.Wiring} {q : Known → ℕ → ℕ} {last : Known → ℕ}
    (hw : ComputableInPolyTime W encKnown encEdgeList)
    (hp : ComputableInPolyTime P encKnown encEdgeList)
    (hq : Names encKnown q)
    (hh : ComputableInPolyTime last encKnown encNat) :
    ComputableInPolyTime (fun z => word (W z) (P z) (q z) (last z)) encKnown encEdgeList := by
  have hx := ComputableInPolyTime.fst encKnown encNat
  have hi := ComputableInPolyTime.snd encKnown encNat
  have hl := hq.comp (hx.prod (hi.binary_sub' (.const 2)))
  have hm := (length_list Hub.encPair).comp hp
  have ht := _root_.SmithOdd.Tape.weave_poly (p := fun _ => 0)
    (b := fun _ => contact) (loc := fun z j => q z (j-2))
    (M := fun z => stateAt (W z) (P z)) (m := fun z => (P z).length)
    (.const 0) (Pairing.target_poly hp) (by simpa [stateAt] using hw) hl hm (contact_cost.comp hi)
  exact (cons Hub.encPair).comp ((ComputableInPolyTime.const (0,1)).prod
    ((cons Hub.encPair).comp ((hh.prod (.const (contact 0))).prod ht)))

theorem loom_cost : ComputableInPolyTime (loom M) encKnown encEdgeList :=
  word_cost (q := fun z => (board M z).pos 0) (Slots.input_poly M) (Slots.commands_poly M)
    ((shape_cost M).sized.pos (.fst _ _) (.const 0) (.snd _ _))
    (Frame.last_cost (F := frame M) (shape_cost M).sized)

theorem skeleton_cost : ComputableInPolyTime (skeleton M) encKnown encEdgeList :=
  (loom_cost M).listAppend' (flatMapWithInput (markers_poly M) (piece_cost M))

def contacts := (List.range (Slots.span M z)).map contact
def pinsAt (i : ℕ) := (positive (chain M z i).ring.r).map (terminal i)
def junctions := contacts M z ++ ((markers M z).map ((board M z).pos 0) ++
  (markers M z).flatMap (pinsAt M z))

def runEnds := (List.range (R M z)).map ((board M z).pos 0)

theorem word_ends {n : ℕ} {W P : Pairing.Wiring} (q : ℕ → ℕ)
    (hn : 0 < n) (hw : Matches n W) (hl : legalWord W P = true) :
    (ends (word W P q (q (2*P.length+1)))).Perm
    (0 :: 1 :: ((List.range n).map contact ++ (List.range (2*P.length+2)).map q)) := by
  obtain ⟨hs,hc⟩ := trace_spec hw hl
  have ha := _root_.SmithOdd.Tape.weave_ends
    (M := stateAt W P) (a := Pairing.target P) (p := 0) (m := P.length)
    (fun j => q (j-2)) List.nodup_range (List.mem_range.mpr hn)
    (fun i hi => ⟨List.mem_range.mpr (target_bound (hs _) (hc i hi)),(hc i hi).ne⟩) (hs 0) contact
  rw [List.range'_eq_map_range,List.map_map] at ha
  simp only [Function.comp_def,Nat.add_sub_cancel_left] at ha
  have hf := List.Perm.cons 0 (List.Perm.cons 1 (List.Perm.cons (q (2*P.length+1)) ha))
  apply hf.trans
  rw [List.range_succ (n := 2*P.length+1),List.map_append,List.map_singleton,← List.append_assoc]
  exact .cons _ (.cons _ (List.perm_append_comm (l₁ := [q (2*P.length+1)])))

theorem loom_ends : (ends (loom M z)).Perm (0 :: 1 :: (contacts M z ++ runEnds M z)) := by
  obtain ⟨hw,hl,_⟩ := Slots.root_trace M z (v := fun _ => false) rfl
  exact word_ends ((board M z).pos 0) (by unfold Slots.span; omega) hw hl

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.skeleton_cost
#print axioms SmithOdd.Short.Geometry.loom_ends
