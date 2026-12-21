import PassiveData
import PortCount

/-! The concrete polynomial-time graph, its marked tour for every
accepted tape and the converse for every root hole. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape
open Cslib.Complexity Turing.MultiTapeTM

theorem uniform_tie {p f g : Color ℕ} {x : ℕ} {s a c : Bool}
    (h : Tie x s a f f p) (ht : through p)
    (hs : ∀ k ∈ six (x+19) false true, f k = c)
    (hp : f 30 = c ∧ f 32 = c ∧ f 34 = c)
    (hg : g 0 = p 1) (h0 : g 0 = c) :
    ∀ k, 1 ≤ k → k < 14 → p k = c := by
  have he := (plain h ht)
  have hd := h.1
  simp only [Desired] at he
  rw [List.map_eq_replicate_iff.mpr hs,six_len] at he
  change [p 2,p 3,p 4,p 5,p 6,p 7] = [c,c,c,c,c,c] at he
  simp only [List.cons.injEq,and_true] at he
  unfold through at ht
  have hu : p 8 = c ∧ p 9 = c ∧ p 10 = c ∧ p 11 = c ∧ p 12 = c ∧ p 13 = c := by
    cases s
    · have hh : Respects (signal 7 a) p := hd
      rw [signal_iff] at hh
      cases a <;> simp at hh <;> grind
    · change Side f f p at hd
      unfold Side at hd
      grind
  intro k hk hl
  interval_cases k <;> grind

variable (M : Networks) (z : Known)
theorem in_range {i k : ℕ} (hi : i ∈ ids M z) (hk : k ∈ cells (channel M z i)) :
    k < Slots.span M z := List.mem_range.mp ((ranges M z).mem_iff.mp
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hk⟩)))

theorem cable_range {i k : ℕ} (hi : i ∈ ids M z)
    (hh : k ∈ six (offset M z i+19) false true ∨ k ∈ cables (offset M z i) (others M z i)) :
    k < Slots.span M z := by
  apply in_range M z hi
  rw [cells,← ((ordered M z hi).flatMap_right group).mem_iff,List.flatMap_cons,List.mem_append]
  exact hh.imp ((six_perm ..).mem_iff.mp) ((cable_bag ..).mem_iff.mp)

theorem links_uniform (b : ℕ → Bool) (t : Color ℕ) (c : Bool)
    (h : Respects (bridges M z) t) (ha : agrees M z b (t ∘ (board M z).pos 0) (palette t))
    (hf : ∀ i < Slots.span M z, t (contact i) = c)
    (hg : ∀ i ∈ markers M z, t ((board M z).pos 0 i) = c) :
    Within (bankPins M z) t c := by
  have hw := (bridge_eq M z t).mp h
  rw [data_ident h ha] at hw
  intro x hx
  obtain ⟨I,hI,k,hk,rfl⟩ := (bank_mem M z x).mp hx
  obtain ⟨i,hi,rfl⟩ := (marker_iff M z _).mp hI
  obtain ⟨hh,ht,hm⟩ := hw.2 _ hi
  have hp := ((sig_eq hi _ _ _).mp (ha _ hI)).1.2.1
  rw [pins_from M z hi,List.mem_append] at hk
  rcases hk with hk|hk
  · have hs := span_big M z
    exact uniform_tie (g := fun _ => t ((board M z).pos 0 (mark M z i))) ht hp
      (fun _ he => hf _ (cable_range M z hi (.inl he)))
      ⟨hf _ (by omega),hf _ (by omega),hf _ (by omega)⟩ hh (hg _ hI)
      k (List.mem_range'_1.mp hk).1 (List.mem_range'_1.mp hk).2
  · have hh := (List.map_eq_replicate_iff (l := cables (offset M z i) (others M z i))
      (f := t ∘ contact) (b := c)).mpr (fun x he => hf x (cable_range M z hi (.inr he)))
    rw [hh,len_cables,send] at hm
    exact (List.map_eq_replicate_iff (f := palette t (mark M z i)) (b := c)
      (l := List.range' 14 (6*(others M z i).length))).mp (by rw [List.length_range']; exact hm) k hk

theorem links : Links M z (bridges M z) :=
  ⟨bridge_cover M z,lead_color M z,links_read M z,links_write M z,links_uniform M z⟩

def blockGraph := skeleton M z ++ bridges M z

theorem full_test {a : ℕ} {v : Move} {b : ℕ → Bool}
    (hv : (frame M z).Hole a v) (hd : v.Valid (board M z))
    (hr : v.ring = 0) (hb : b 0 = true) :
    (frame M z).Test (blockGraph M z) a (state ((frame M z).write a v b)).missing ↔
      a = publicEnd M z ∧ v = publicMove ∧ Accepted M z ((markers M z).map (fun i => !b i)) :=
  (passive_test (links M z) hv hd hr hb).trans (public_iff M z hv hr b)

theorem initialized {w : Name} (hw : Accepted M z w) :
    (frame M z).Test (blockGraph M z) (publicEnd M z) (state (place M (z,w))).missing := by
  apply (full_test M z (pub_hole M z) (pub_valid M z) rfl
    (b := flags M z w) (by simp [flags])).mpr
  refine ⟨rfl,rfl,?_⟩
  rw [← phases_write M z _ (a := publicEnd M z) (d := place M (z,w)) (v := publicMove) rfl rfl,
    phases_inverse M z (accepted_len M z hw) rfl]
  exact hw

def coupled : (frame M z).PairedEnds :=
  ⟨skeleton M z,bridges M z,assembled M z,(initialized M z (supplied M z)).clean⟩

def wires := (coupled M z).wiring

theorem wires_cost : Hub.Efficient encKnown (wires M) :=
  Frame.efficient (shape_cost M).sized (coupled M) (skeleton_cost M) (bridges_cost M)

theorem valid_tape {w : Name} (hw : Accepted M z w) :
    (state (place M (z,w))).Valid (wires M z).layout := by
  apply ((coupled M z).valid _).mpr
  exact ⟨_,(pub_hole M z).port,rfl,place_matching M z _ w,initialized M z hw⟩

theorem root_converse {a : ℕ} {v : Move} {d : Hub.Code}
    (hv : (frame M z).Hole a v) (hr : v.ring = 0)
    (hp : d.1 = Frame.port a) (hm : Frame.Matching (coupled M z) a d)
    (ht : (frame M z).Test (blockGraph M z) a (state d).missing) :
    a = publicEnd M z ∧ Accepted M z (phases M (z,d)) ∧
      state d = state (place M (z,phases M (z,d))) := by
  obtain ⟨hd,b,hb,he⟩ := hm.root_code hv hr hp
  rw [he] at ht
  obtain ⟨rfl,rfl,hw⟩ := (full_test M z hv hd hr hb).mp ht
  exact ⟨rfl,by rw [phases_write M z b hr he]; exact hw,normalize_flags M z b he⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.wires_cost
#print axioms SmithOdd.Short.Geometry.valid_tape
#print axioms SmithOdd.Short.Geometry.root_converse
