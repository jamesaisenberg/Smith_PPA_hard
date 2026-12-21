module

public import Borrowed

@[expose] public section

/-! Local colorings for all blocks off the distinguished visit. -/
namespace SmithOdd.Short.Geometry
open Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i j : ℕ} {w h C v : Color ℕ}
  {s : Schedule.Bank} {r : Bool}

def control (M : Networks) (z : Known) (i : ℕ) (v : Color ℕ) :=
  Block.read v (Slots.resolve M z (owner M z i)).1
def Exterior (M : Networks) (z : Known) (i : ℕ) (v w : Color ℕ) :=
  let u := Slots.resolve M z (owner M z i)
  Face (control M z i v) (Block.read v u.2.1) (Block.read v u.2.2.1) w

def enterColor (M : Networks) (z : Known) (i : ℕ) (C w : Color ℕ) (k : ℕ) :=
  if i = y M z ∧ k = 28 then w 25 else C k

structure Sector (M : Networks) (z : Known) (i : ℕ) (s : Schedule.Bank) (C v w h : Color ℕ)
    (j : ℕ) (f d : Color ℕ) : Prop where
  patch : PatchOK i v h d (atKey M z j)
  word : ∃ m, s j = Slots.place M z j (Slots.localState m) ∧
    Respects (Slots.localState m) (draw (Slots.left M z j)
      (enterColor M z i C w (Slots.left M z j)) (C (Slots.right M z j)) f)
  off : agreesOff f d
  fixed : i ≠ y M z → f = d
  side : i = y M z → j = 0 → split6 w f d

theorem sector (hs : Snapshot M z i s r) (he : Edges M z i h C w) (hw : Exterior M z i v w)
    (hj : j ∈ keys M z) (hne : j ≠ owner M z i) :
    ∃ f d, Sector M z i s C v w h j f d := by
  obtain ⟨m,hm,hh⟩ := hs.idle j hj hne
  have ht := he.rest j hj hne
  by_cases hx : i = y M z ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hx
    have hr := (x_slot M z).2
    have hu : m = none := hh (by rw [hr]; exact .inr (.inr (.inl rfl)))
    subst m
    have ha := he.turn
    have hb := he.begin
    have hc := (y_slot M z).1
    rw [hc] at ha
    rw [hc] at hb
    have hc' : C 28 = w 31 := by rw [show C 28 = C 2 from ha,hb]
    have hl := (Slots.positions M z).2.1
    rw [Band,atKey,hl,hr,hc'] at ht
    simp only [Exterior,control,(y_slot M z).2] at hw
    obtain ⟨f,d,hp,hy,ho,hl'⟩ := shared_fill M z hw ht
    refine ⟨f,d,?_,⟨none,hm,?_⟩,ho,fun h => (h rfl).elim,fun _ _ => hl'⟩
    · rw [atKey,hl,hr]; exact hp
    · rw [hl,enterColor,ite_eq_left ⟨rfl,rfl⟩]; exact hy
  have hy : ¬(i = y M z ∧ Slots.left M z j = 28) := by
    rintro ⟨hi,hj'⟩
    refine hx ⟨hi,Slots.addr_inj M z hj ?_⟩
    have := (Slots.positions M z).2.1
    unfold Slots.left at hj' this
    omega
  obtain ⟨f,hf,hg⟩ := idle_fill v (show Trail _ _ (four _ _) _ _ from ht) hh
  refine ⟨f,f,hf,⟨m,hm,?_⟩,fun _ _ _ _ => rfl,fun _ => rfl,fun ha hb => (hx ⟨ha,hb⟩).elim⟩
  rw [enterColor,ite_eq_right hy]
  exact hg

theorem sectors (hs : Snapshot M z i s r) (he : Edges M z i h C w) (hw : Exterior M z i v w) :
    ∃ F D : ℕ → Color ℕ, ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C v w h j (F j) (D j) := by
  have hh : ∀ j, ∃ f d, j ∈ keys M z → j ≠ owner M z i → Sector M z i s C v w h j f d := by
    intro j
    by_cases hh : j ∈ keys M z ∧ j ≠ owner M z i
    · obtain ⟨f,d,ha⟩ := sector hs he hw hh.1 hh.2
      exact ⟨f,d,fun _ _ => ha⟩
    exact ⟨w,w,fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose F D hFD using hh
  exact ⟨F,D,hFD⟩

end SmithOdd.Short.Geometry
