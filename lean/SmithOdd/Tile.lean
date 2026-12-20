module
public import SmithOdd.HubOrientation

/-! Fixed-size blocks for local instructions. Every block has three
six-contact inputs. The data on 13–14, 21–22 and 23–24 is constant.
A test rejects exactly when all three inputs are true. A write changes
the third input from zero to the conjunction of the first two. -/
@[expose] public section
namespace SmithOdd.Pairing.Tile
open Network Tape Schedule

def pairs : Wiring := (List.range 12).map (fun j => (2*j,2*j+1))
def pad : Wiring := [(13,14),(21,22),(23,24)]
def data (x y z : Bool) := signal 1 x ++ signal 7 y ++ signal 15 z ++ pad

/-- The first AND leaves its six ports at 3,4,5,10,11,14. -/
def testHead : Wiring := gate ++ [(4,5),(16,17),(5,3),(18,19)]
def test : Routes := (pairs,testHead,(11,10),testHead ++ [(11,10)])
def choice : Routes := (pairs,[],(23,22),[(23,22)])

def positions : List ℕ := [0,3,4,5,10,11,14,15,16,17,18,19,20,21]
def writeName (j : ℕ) := positions.getD j 0

def write : Routes :=
  (pairs,gate ++ rename writeName routeB,(4,5),gate ++ rename writeName routeA)

def closedColor (W : Wiring) (L : List ℕ) :=
  W.all fun c => L.contains c.1 == L.contains c.2

theorem closedColor_ok {W : Wiring} {L : List ℕ} (h : closedColor W L = true) :
    Respects W (fun u => L.contains u) :=
  fun e he => beq_iff_eq.mp (List.all_eq_true.mp h e he)

def check (U Z : Wiring) (v : Bool) :=
  let L := follow U Z 0 24
  if v then (List.range 24).all fun i => L.contains i
  else L.contains 0 && closedColor U L && closedColor Z L &&
    (List.range' 1 23).any fun i => !(L.contains i)

theorem check_ok {U Z : Wiring} {v : Bool} (h : check U Z v = true) :
    through 0 24 Z U ↔ v = true := by
  cases v with
  | true =>
    simp only [check,ite_true,List.all_eq_true,List.contains_iff_mem] at h
    exact iff_of_true (fun f hu hz i hi => (follow_mono hu hz (h i
      (List.mem_range.mpr hi.2))).symm) rfl
  | false =>
    simp only [check,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.any_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h0,hu⟩,hz⟩,i,hi,hf⟩ := h
    have hh : Inside 0 24 i := by
      obtain ⟨k,hk,he⟩ := List.mem_range'.mp hi
      unfold Inside; omega
    exact iff_of_false (fun ht => Bool.false_ne_true
      (hf.symm.trans ((ht _ (closedColor_ok hu) (closedColor_ok hz) i hh).trans h0)))
      Bool.false_ne_true

def verify (R : Routes) (Z : Wiring) (s : Bool) (v : Bool) : Bool :=
  check (side R s) Z v &&
    (if v then (history (base R) (route R s)).all fun U => check U Z true else true)

structure PrefixOK (R : Routes) (Z : Wiring) (s v : Bool) : Prop where
  exact : through 0 24 Z (side R s) ↔ v = true
  safe : through 0 24 Z (side R s) →
    ∀ k, through 0 24 Z (stateAt (base R) (route R s) k)

theorem verified {R : Routes} {Z : Wiring} {s v : Bool} (h : verify R Z s v = true) :
    PrefixOK R Z s v := by
  rw [verify,Bool.and_eq_true] at h
  have he := check_ok h.1
  refine ⟨he,fun ht k => ?_⟩
  have hc := h.2
  rw [ite_eq_left (he.mp ht),List.all_eq_true] at hc
  exact (check_ok (hc _ (state_mem _ _ k))).mpr rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem base_matches : Matches 24 pairs := matching_sound (by decide +kernel)

theorem test_good : Good test :=
  Good.simple ⟨base_matches.nodup,List.mem_cons_self⟩ (by decide +kernel)

theorem choice_good : Good choice :=
  Good.simple ⟨base_matches.nodup,List.mem_cons_self⟩ (by decide +kernel)

theorem write_good : Good write := by
  have hs : Sparse (base write) := ⟨base_matches.nodup,List.mem_cons_self⟩
  have hp : ∀ s, legalWord (base write) (route write s) = true := by decide +kernel
  have hc : legal (side write false) (center write) = true := by decide +kernel
  refine ⟨hs,hp,hc,?_⟩
  have he : same 24 (step (side write false) (center write)) (side write true) = true := by
    decide +kernel
  have h0 : Matches 24 (base write) := base_matches
  have h2 := run_matches h0 (hp true)
  have h1 := (legal_step (run_matches h0 (hp false)) hc).1
  intro i
  by_cases hi : i < 24
  · exact beq_iff_eq.mp (List.all_eq_true.mp he i (List.mem_range.mpr hi))
  · exact ((absent (mt h1.mem.mp hi)).2).trans (absent (mt h2.mem.mp hi)).2.symm

theorem test_ok (x y z s : Bool) :
    PrefixOK test (data x y z) s (!(s && x && y && z)) := by
  apply verified
  cases x <;> cases y <;> cases z <;> cases s <;> decide +kernel

theorem write_ok (x y z s : Bool) :
    PrefixOK write (data x y z) s (z == (s && x && y)) := by
  apply verified
  cases x <;> cases y <;> cases z <;> cases s <;> decide +kernel

theorem choice_ok (x y z s : Bool) :
    PrefixOK choice (data x y z) s (!s) := by
  apply verified
  cases x <;> cases y <;> cases z <;> cases s <;> decide +kernel

end SmithOdd.Pairing.Tile
