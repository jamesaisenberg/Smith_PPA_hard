import Shrink
/-! The bridges touch only program contacts, marker sockets and positive
ring terminals. Independently of any chosen phase, terminal 1 goes to
its own marker. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable (M : Networks) (z : Known)

def Data (b : ℕ → Bool) := Slots.data M z (assignment M z b)
def pinColors (u t : Color ℕ) (i : ℕ) := feed ((frame M z).row u 0 i) (palette t i)

def Bridges (D : Pairing.Wiring) (f g : Color ℕ) (p : Palette) :=
  ∀ t, (frame M z).Access t f g p → Respects D t

def agrees (b : ℕ → Bool) (g : Color ℕ) (p : Palette) :=
  ∀ i ∈ markers M z, Respects (signals M z i (b i)) (feed (g i) (p i))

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

variable {M z} {D : Pairing.Wiring} {a : ℕ} {v : Move} {b : ℕ → Bool}
  {t u f g q : Color ℕ} {p : Palette}

theorem marker_lt {i : ℕ} (hi : i ∈ markers M z) : i ≤ 2*L M z := by
  obtain ⟨_,hh,rfl⟩ := (marker_iff M z _).mp hi
  have := (mark_bound M z hh).2
  unfold R at this
  omega

theorem Frame.fill (F : Frame) (q : Color ℕ) (p : Palette) :
    ∃ u, (∀ i ≤ F.B.size 0, F.path u i = q i) ∧
      ∀ i ∈ F.B.children, ∀ k < F.B.size i, F.row u i k = p i k := by
  obtain ⟨u,h0,hu⟩ := F.B.realize (q 0) (fun i k => if i = 0 then q (k+1) else p i k)
  refine ⟨u,?_,?_⟩
  · rintro (_|i) hi
    · exact h0
    rw [Frame.path_succ,row,hu 0 F.B.root i hi,ite_eq_left rfl]
  · intro i hi k hk
    rw [row,hu i (F.B.child hi) k hk,ite_eq_right (F.B.child_ne hi)]

theorem Frame.path_line {F : Frame} {j : ℕ}
    (hu : ∀ i ≤ F.B.size 0, F.path u i = q i)
    (hh : ∀ i < F.B.size 0, omitEdge j i = false → q i = q (i+1)) :
    F.LineAt j u := by
  intro i hi he
  rw [hu i (by omega),hu _ hi,hh i hi he]

theorem lift_child {i : ℕ} (hi : i ∈ markers M z) (hv : (frame M z).Hole a v)
    (hn : i ≠ v.ring) (hat : (frame M z).Attached a u t)
    (hac : (frame M z).Access t f g p) (hg : (frame M z).row u 0 i = g i)
    (hs : Respects (signals M z i (b i)) (feed (g i) (p i)))
    (hu : ∀ k < (board M z).size i, (frame M z).row u i k =
      Frame.realized (chain M z i).response (b i) (feed (g i) (p i)) k) :
    (frame M z).Passive i (b i) u ∧ Respects (piece M z i) t := by
  have he : palette t i = p i := funext (hac.2.2 i)
  apply (shrink hi hv hn hat (b i)).mpr
  rw [he,hg]
  exact ⟨hs,hu⟩

attribute [local irreducible] Slots.commands Slots.input Slots.data
set_option maxHeartbeats 100000 in
theorem to_path (h : Links M z D) (hv : (frame M z).Hole a v) (hr : v.ring = 0)
    (hd : v.Valid (board M z)) (hb : b 0 = true)
    (ht : (frame M z).Test (skeleton M z ++ D) a (state ((frame M z).write a v b)).missing) :
    Natural (Slots.span M z) (Slots.input M z) (Slots.commands M z) (Data M z b)
      (position v) (decide (a = 1)) := by
  intro f g q hprog hdata hrout
  obtain ⟨p,hp,hbr⟩ := h.write b f g hdata
  let F := frame M z
  obtain ⟨u,hu,hc⟩ := F.fill q (fun i => Frame.realized (chain M z i).response (b i)
    (feed (g i) (p i)))
  obtain ⟨t,hat,hac,hw⟩ := put_root (p := p) hv hr hu hprog hrout
  have hi (i) (hi : i ∈ markers M z) :
      F.Passive i (b i) u ∧ Respects (piece M z i) t := by
    have hn : i+1 ≠ position v := by
      intro he
      unfold position at he
      split at he
      · omega
      · exact hv.free.2.2.2 hr ((Nat.succ.inj he) ▸ hi)
    have hg := hrout.2.2.1 i (marker_lt hi)
    rw [ite_eq_right hn] at hg
    have he : F.row u 0 i = g i :=
      (hu (i+1) (F.B.bound _ hi)).trans hg.symm
    exact lift_child (b := b) hi hv (by rw [hr]; exact F.B.child_ne hi)
      hat hac he (hp i hi) (hc i hi)
  have hk := (Frame.passive_iff a hd hr hb (u := u)).mpr
    ⟨Frame.path_line hu hrout.2.2.2,fun i hh => (hi i hh).1⟩
  obtain ⟨hU,hT⟩ := ht u t hk ((whole_iff M z D t).mpr
    ⟨⟨hw,fun i hh => (hi i hh).2⟩,hbr _ hac⟩) hat
  have h0 : u 0 = q 0 := hu 0 (Nat.zero_le _)
  have hl (x) (hx : x ∈ ends (loom M z)) : t x = q 0 :=
    (hT x (by rw [ends_append,skeleton,ends_append]; exact List.mem_append_left _ (List.mem_append_left _ hx))).trans h0
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [← congrFun hac.1 i]
    exact hl _ ((loom_ends M z).mem_iff.mpr
      (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi))))))
  · intro i hi
    change i ≤ 2*L M z at hi
    have he := hac.2.1 i (by rw [end_slot]; omega)
    rw [← he]
    apply hl
    rw [(loom_ends M z).mem_iff]
    exact .tail _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_range.mpr (by unfold R; omega)))))
  · rintro (_|k) hk
    · rfl
    have hw' : k < F.B.size 0 := hk
    exact (hu _ hk).symm.trans ((hU _ (F.B.pos_mem F.B.root hw')).trans h0)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.to_path
