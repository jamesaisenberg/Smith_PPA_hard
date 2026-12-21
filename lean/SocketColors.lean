import RootPorts

/-! Color extension across the three families of junctions. Contact
and terminal colors may be prescribed even outside the finite support.
A path socket has to agree with the core only at actual free ends. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
abbrev Palette := ℕ → Color ℕ

variable {M : Networks} {z : Known} {u t f g q : Color ℕ} {a : ℕ} {v : Move}
variable {F : Frame}

def Frame.Access (F : Frame) (t : Color ℕ) (f g : Color ℕ) (p : Palette) :=
  t ∘ contact = f ∧ (∀ k < F.endSlot, t (F.B.pos 0 k) = g k) ∧
    ∀ i k, t (terminal i k) = p i k

theorem Frame.paint (F : Frame) (a : ℕ) (u f g : Color ℕ) (p : Palette)
    (h : ∀ i < F.endSlot, i ∉ F.B.children → u (F.redirect a (F.B.pos 0 i)) = g i) :
    ∃ t, F.Attached a u t ∧ F.Access t f g p := by
  obtain ⟨r,_,hr⟩ := F.B.realize false (fun _ => g)
  let pt : ℕ × ℕ → ℕ := fun x => terminal x.1 x.2
  have ht : Function.Injective pt := fun _ _ he => Prod.ext
    (terminal_inj he).1 (terminal_inj he).2
  let pin := Function.invFun pt
  let t : Color ℕ := fun x =>
    if x%4 = 3 then f (x/4)
    else if x%4 = 1 ∧ 1 < x then p (pin x).1 (pin x).2
    else if x ∈ F.ends then u (F.redirect a x) else r x
  refine ⟨t,?_,?_,?_,?_⟩
  · intro x hx
    have he : x = 1 ∨ x%2 = 0 := by
      by_cases hn : x = 1
      · exact .inl hn
      have hh := F.ends_core hx
      rw [Frame.atCore,ite_eq_right hn] at hh
      exact .inr (F.B.even_label hh)
    simp only [t,ite_eq_left hx]
    split_ifs <;> first | rfl | omega
  · funext i
    have hc : contact i%4 = 3 := by unfold contact; omega
    simp only [Function.comp_apply,t,ite_eq_left hc]
    exact congrArg f (by unfold contact; omega)
  · intro i hi
    have hk : i < F.B.size 0 := lt_trans hi F.end_lt
    have he := F.B.even_label (F.B.pos_mem F.B.root hk)
    simp only [t,ite_eq_right (by omega : F.B.pos 0 i%4 ≠ 3),
      ite_eq_right (by omega : ¬(F.B.pos 0 i%4 = 1 ∧ 1 < F.B.pos 0 i))]
    split
    next hx => exact h i hi (fun hh => F.socket_busy hh hx)
    exact hr 0 F.B.root i hk
  · intro i k
    have hh : pin (terminal i k) = (i,k) := Function.leftInverse_invFun ht (i,k)
    have he : terminal i k %4 = 1 ∧ 1 < terminal i k := by unfold terminal; omega
    simp only [t,ite_eq_right (by omega : terminal i k%4 ≠ 3),ite_eq_left he,hh]

theorem Frame.Hole.free_socket (hv : F.Hole a v)
    (hr : v.ring = 0) (hf : a = 1 → position v = F.B.size 0)
    {i : ℕ} (hi : i < F.endSlot) :
    F.redirect a (F.B.pos 0 i) = if i+1 = position v then 0 else F.B.pos 0 i := by
  have hk := lt_trans hi F.end_lt
  have he : F.B.pos 0 i = a ↔ i+1 = position v := by
    rw [hv.redir_root hr hk]
    apply and_iff_left_of_imp
    intro hh ha
    have := hf ha
    unfold endSlot at hi
    omega
  simp only [redirect,F.normal (F.B.pos_mem F.B.root hk),he]

theorem Frame.Hole.private_socket (hv : F.Hole a v) (hn : v.ring ≠ 0)
    {i : ℕ} (hi : i < F.B.size 0) : F.redirect a (F.B.pos 0 i) = F.B.pos 0 i := by
  have he : F.B.pos 0 i ≠ a := by
    rw [hv.active_port hn]
    exact fun h => hn (((F.B.pos_eq F.B.root hi hv.free.1 hv.free.2.1).mp h).1.symm)
  rw [redirect,ite_eq_right he,F.normal (F.B.pos_mem F.B.root hi)]

theorem program_congr (M : Networks) (z : Known) (f : Color ℕ) {g g' : Color ℕ}
    (hg : ∀ i ≤ 2*L M z, g i = g' i) :
    program M z f g ↔ program M z f g' := by
  obtain ⟨hw,hl,_⟩ := Slots.root_trace M z (v := fun _ => false) rfl
  exact _root_.SmithOdd.Tape.fixed_congr (fun _ _ => rfl) (fun i hi =>
    ((trace_spec hw hl).2 i hi).ne) hg

theorem end_slot (M : Networks) (z : Known) : (frame M z).endSlot = 2*L M z+1 := rfl

theorem Frame.Hole.put_root_aux {p : Palette} (hv : F.Hole a v) (hr : v.ring = 0)
    {m : ℕ} (hm : F.B.size 0 = T m) (hf : a = 1 → position v = F.B.size 0)
    (hu : ∀ i ≤ T m, F.path u i = q i)
    (hrout : Routed m (position v) (decide (a = 1)) (f 0) g q) :
    ∃ t, F.Attached a u t ∧ F.Access t f g p ∧ t 0 = t 1 ∧ t F.last = t (contact 0) := by
  have hs : u 0 = q 0 := hu 0 (by omega)
  have he : u F.last = q (T m) := by rw [← hu _ le_rfl,←hm,F.path_end]
  obtain ⟨t,hat,hac⟩ := F.paint a u f g p (by
    intro i hi _
    rw [hv.free_socket hr hf hi]
    unfold endSlot at hi
    rw [hm,T] at hi
    rw [hrout.2.2.1 i (by omega)]
    split
    · exact hs
    · exact hu (i+1) (by unfold T; omega))
  obtain ⟨h1,h2⟩ := hv.root_ends hr hat hf
  refine ⟨t,hat,hac,?_,?_⟩
  · rw [hv.atStart hat,h1,hs,he,hm]
    exact hrout.1
  · have h0 : t (contact 0) = f 0 := congrFun hac.1 0
    rw [h0,h2,he,hs,hm]
    exact hrout.2.1.symm

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.Frame.Hole.put_root_aux
