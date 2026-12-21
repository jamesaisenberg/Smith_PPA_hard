module

public import CenterView

@[expose] public section

/-! Read the exterior inductively. A sextuple is entered at its last
contact and left at its first. Its two middle pairs carry equal colors. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Short.Tape

inductive Flow : Bool → List Bool → Bool → Prop
  | nil (a) : Flow a [] a
  | step {a b : Bool} {B : List Bool} (d e f : Bool) :
      Flow d B b → Flow a (d::e::e::f::f::a::B) b

variable {a b c d e f : Bool} {A B : List Bool}
theorem Flow.append (h : Flow a A b) (k : Flow b B c) : Flow a (A++B) c := by
  induction h with
  | nil => exact k
  | step d e f h ih => exact .step d e f (ih k)

theorem Flow.split {n : ℕ} (h : Flow a (A++B) b) (hl : A.length = 6*n) :
    ∃ c, Flow a A c ∧ Flow c B b := by
  induction n generalizing a A with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (by simpa using hl : A.length = 0)
    exact ⟨a,.nil _,h⟩
  | succ n ih =>
    obtain ⟨p,q,r,s,t,u,C,rfl⟩ :
        ∃ p q r s t u C, A = p::q::r::s::t::u::C := by
      rcases A with _|⟨_,A⟩
      · simp only [List.length_nil] at hl; omega
      rcases A with _|⟨_,A⟩
      · simp only [List.length_cons,List.length_nil] at hl; omega
      rcases A with _|⟨_,A⟩
      · simp only [List.length_cons,List.length_nil] at hl; omega
      rcases A with _|⟨_,A⟩
      · simp only [List.length_cons,List.length_nil] at hl; omega
      rcases A with _|⟨_,A⟩
      · simp only [List.length_cons,List.length_nil] at hl; omega
      rcases A with _|⟨_,A⟩
      · simp only [List.length_cons,List.length_nil] at hl; omega
      exact ⟨_,_,_,_,_,_,_,rfl⟩
    simp only [List.cons_append] at h
    cases h with
    | step _ _ _ hh =>
      obtain ⟨c,hc,he⟩ := ih hh (by simp only [List.length_cons] at hl; omega)
      exact ⟨c,.step _ _ _ hc,he⟩

def middleRow : Pairing.Wiring :=
  [(3,4),(16,20),(9,17),(10,1),(2,11),(8,21),(22,13),(14,23),
    (12,15),(6,7),(18,19),(24,25)]

theorem mid_table : removeAt 0 Fast.thirdRow = middleRow := by decide +kernel

structure Face (a t x : Bool) (w : Color ℕ) : Prop where
  row : Respects middleRow w
  first : Respects (signal 1 t) w
  second : Respects (signal 7 x) w
  third : Respects (signal 13 a) w
  last : Respects (signal 25 a) w

theorem Face.end_eq {w : Color ℕ} (h : Face a b c w) : w 24 = w 25 :=
  h.row (24,25) (by decide)

def screen (n : ℕ) (a t x : Bool) := (CompactChain.build n).exterior a t x
theorem screen_ports (n : ℕ) (a t x : Bool) :
    ∀ j < 14+6*n, (screen n a t x).port j = if j < 14 then Fast.port j else 32+(j-14) := by
  induction n with
  | zero =>
    intro j hj
    rw [ite_eq_left (by omega : j < 14)]
    rfl
  | succ n ih =>
    intro j hj
    change (if j < (CompactChain.build n).ring.r then (screen n a t x).port j
      else (screen n a t x).width + (j-(CompactChain.build n).ring.r)) = _
    have hl := CompactChain.layout n
    rw [hl.1,show (screen n a t x).width = _ from hl.2.2.2.1 a t x]
    split
    · exact ih j (by omega)
    · rw [ite_eq_right (by omega : ¬ j < 14)]; omega

theorem screen_allows {a t x : Bool} {n : ℕ} {w : Color ℕ}
    (h : (screen n a t x).allows w) :
    Face a t x w ∧ Flow (w 31) (send w 32 (6*n)) (w 0) := by
  induction n generalizing w with
  | zero =>
    change Respects (Fast.outside a t x) w at h
    simp only [Fast.outside,mid_table,respects_append,respects_cons] at h
    obtain ⟨⟨⟨⟨⟨hr,h0,_⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
    refine ⟨⟨hr,h1,h2,h3,h4⟩,?_⟩
    rw [h0]
    exact .nil _
  | succ n ih =>
    let E := screen n a t x
    let u := E.close true w
    have hw : E.width = 32+6*n := (CompactChain.layout n).2.2.2.1 a t x
    change E.allows u ∧ w (E.width+1) = w (E.width+2) ∧ w (E.width+3) = w (E.width+4) ∧
      w E.width = w 0 at h
    obtain ⟨hr,hf⟩ := ih h.1
    have he (k : ℕ) (hk : k ≠ 0) : u k = w k := ite_eq_right hk
    have hu : u 0 = w (E.width+5) := rfl
    have hmid : Respects middleRow w :=
      (Pairing.respects_congr (f := u) (g := w) (fun k hk => he k (by
        rintro rfl; exact absurd hk (by decide : 0 ∉ ends middleRow)))).mp hr.row
    have hs (k : ℕ) (b : Bool) (hk : 0 < k) (hh : Respects (signal k b) u) :
        Respects (signal k b) w :=
      (Pairing.respects_congr (f := u) (g := w) (fun j hj => he j (by
        rw [(Schedule.Grid.signal_ends ..).mem_iff,List.mem_range'_1] at hj; omega))).mp hh
    refine ⟨⟨hmid,hs _ _ (by decide) hr.first,hs _ _ (by decide) hr.second,
      hs _ _ (by decide) hr.third,hs _ _ (by decide) hr.last⟩,?_⟩
    have hm : send u 32 (6*n) = send w 32 (6*n) := List.map_eq_map_iff.mpr (fun k hk =>
      he k (by rw [List.mem_range'_1] at hk; omega))
    rw [hm,he 31 (by decide),hu] at hf
    rw [Nat.mul_succ,send_add,←hw]
    apply hf.append
    change Flow _ [w E.width,w (E.width+1),w (E.width+2),w (E.width+3),w (E.width+4),w (E.width+5)] _
    rw [h.2.1,h.2.2.1,h.2.2.2]
    exact .step _ _ _ (.nil _)

end SmithOdd.Short.Geometry
