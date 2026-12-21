import OpenPins

/-! Transfer a cut of the exterior to the actual fixed wires and program.
No acceptance or consistency is assumed of any candidate phase vector. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i : ℕ} {w C f d g : Color ℕ}
  {F : ℕ → Color ℕ} {b : ℕ → Bool}

theorem other_bundle {j : ℕ} (hne : j ≠ i) (he : i ≠ y M z → f = d) (g : Color ℕ) :
    bundle M z j f d g (paint M z g d j) := by
  have hh := (paint_spec M z g d j).1
  by_cases hy : j = y M z
  · rw [he (fun hi => hne (hy.trans hi.symm))]
    exact hh
  simpa only [bundle,Tie,decide_eq_false hy,Bool.false_eq_true,ite_false] using hh

theorem paint_open (hi : i ∈ ids M z) (ha : bundle M z i f d g (exposed w))
    (hn : Respects (neutral M z) d)
    (hr : ∀ j ∈ ids M z, j ≠ i → responses M z j (b (mark M z j)) d)
    (ho : agreesOff f d) (he : i ≠ y M z → f = d) :
    ∃ p, Bridges M z (bridges M z) f g p ∧
      (∀ j ∈ markers M z, j ≠ mark M z i →
        Respects (signals M z j (b j)) (feed (g j) (p j))) ∧ p (mark M z i) = exposed w := by
  let p : Palette := fun j => if j = mark M z i then exposed w else paintAll M z g d j
  have hp : p (mark M z i) = exposed w := ite_eq_left rfl
  have hh (j) (hj : j ∈ ids M z) (h : mark M z j ≠ mark M z i) :
      p (mark M z j) = paint M z g d j := by
    simp [p,h,paintAll,child_mark M z hj]
  refine ⟨p,write_wired ⟨hn,?_⟩ ho,?_,hp⟩
  · intro j hj
    by_cases h : mark M z j = mark M z i
    · obtain rfl := mark_inj M z ((id_iff M z j).mp hj).2 ((id_iff M z i).mp hi).2 h
      rw [hp]; exact ha
    rw [hh j hj h]
    exact other_bundle (fun heq => h (congrArg _ heq)) he g
  intro J hJ h
  obtain ⟨j,hj,rfl⟩ := (marker_iff M z J).mp hJ
  rw [hh j hj h]
  obtain ⟨hb,ht⟩ := paint_spec M z g d j
  exact (passive_channel hj hb ht _).mpr (hr j hj (fun e => h (congrArg _ e)))

theorem reflect_colors (hi : i ∈ ids M z) (hw : Exterior M z i (assignment M z b) w)
    (hf : Pieces M z i C w F f) (hu : ∀ k < Slots.span M z, f k = f 0)
    (hp : ∀ k ∈ positive (chain M z (mark M z i)).ring.r, exposed w k = f 0) :
    ∀ k < 32+6*(others M z i).length, w k = f 0 := by
  rw [extra_width M z hi] at hp
  have hh (k) (hk : 0 < k) (hl : k < 14+6*(others M z i).length) :=
    hp k (positive_mem.mpr ⟨hk,hl⟩)
  have hb : offset M z i+26 ≤ Slots.span M z-2 := Slots.right_bound (owner_domain M z hi)
  have h24 : w 24 = f 0 := hh 7 (by decide) (by omega)
  have h25 := (show Face _ _ _ _ from hw).end_eq.symm.trans h24
  intro k hk
  by_cases h0 : k = 0
  · subst k; exact hf.zero.symm
  by_cases h1 : k < 24
  · have ht : f (offset M z i+k) = w k := (hf.main k (by omega) h1.le).trans (ite_eq_right h1.ne)
    exact ht.symm.trans (hu _ (by omega))
  by_cases h2 : k < 32
  · have h3 : 24 ≤ k := by omega
    interval_cases k
    · exact h24
    · exact h25
    · exact hh 8 (by decide) (by omega)
    · exact hh 9 (by decide) (by omega)
    · exact hh 10 (by decide) (by omega)
    · exact hh 11 (by decide) (by omega)
    · exact hh 12 (by decide) (by omega)
    · exact hh 13 (by decide) (by omega)
  have ht := hh (k-18) (by omega) (by omega)
  rwa [exposed,ite_eq_right (by omega),show 32+(k-18-14) = k by omega] at ht

set_option maxHeartbeats 800000 in
theorem openings (M : Networks) (z : Known) : Openings M z (bridges M z) := by
  intro I hI b
  obtain ⟨i,hi,rfl⟩ := (marker_iff M z I).mp hI
  let v := assignment M z b
  let u := Slots.resolve M z (owner M z i)
  let a := control M z i v
  let t := Block.read v u.2.1
  let x := Block.read v u.2.2.1
  let n := (others M z i).length
  refine ⟨a,t,x,?_⟩
  rw [chain,child_mark M z hi,←extra_eq M z hi]
  change Exposure M z (bridges M z) b (mark M z i) (screen n a t x)
  intro w hw
  obtain ⟨hc,ht⟩ := screen_allows hw
  have he : Exterior M z i (assignment M z b) w := hc
  obtain ⟨s,r,hs⟩ := snapshot M z hi
  obtain ⟨h,hh⟩ := prescribe_stream M z hi w
  obtain ⟨C,hC⟩ := boundaries (h := h) (w := w) hi (by rw [hh]; exact ht)
  obtain ⟨F,D,hFD⟩ := sectors hs hC he
  have hf := pieces hi C w F
  have hd := pieces hi C w D
  obtain ⟨ho,heq⟩ := off_paste hf hd (fun k hk => by
    simp [fill,show Slots.span M z - 1 ≤ k by omega]) hFD
  obtain ⟨g,hg,hu,h5⟩ := program_open hi hs hC he hf hFD
  obtain ⟨hn,hr,hst⟩ := data_open hi he hd hFD
  have ha := exposed_bundle hi he hf hd hFD h5 (hst.trans hh)
  obtain ⟨p,hp,hpass,hpin⟩ := paint_open hi ha hn hr ho heq
  refine ⟨_,g,p,hg,hu,hp,hpass,?_,?_,?_⟩
  · exact hf.zero.trans (exposed_eq (n := n) a t x w 0 (by omega))
  · intro k hk
    rw [hpin]
    exact exposed_eq _ _ _ _ _ (by rw [extra_width M z hi] at hk; exact (positive_mem.mp hk).2)
  intro hflat _ hterm k hk
  have hp' := hterm _ hI
  rw [hpin] at hp'
  rw [show (screen n a t x).width = _ from (CompactChain.layout n).2.2.2.1 a t x] at hk
  exact reflect_colors hi he hf hflat hp' k hk

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.openings
