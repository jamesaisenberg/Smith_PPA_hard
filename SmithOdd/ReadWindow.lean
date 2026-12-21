module
public import SmithOdd.ReadNew

/-! Insert a six-contact read just before the return to the hub.
The old exterior sees the first end in place of the hub. -/
@[expose] public section
namespace SmithOdd.Hub.Window
open Network Pairing
variable (E : Window) {r : ℕ} (rev : Bool)

structure Ready (E : Window) (r : ℕ) : Prop where
  positive : 0 < E.width
  pivot : E.port 0 = 0
  pins : ∀ i < r, E.port i < E.width ∧ (E.port i = 0 → i = 0)
  flat : ∀ a, E.allows (fun _ => a)
  congr : ∀ f g, (∀ i < E.width, f i = g i) → E.allows f → E.allows g

theorem writer_ready (a t x : Bool) : (writer a t x).Ready 14 := by
  have hb : ∀ i : Fin 14, SelectorBlock.port i < 38 ∧
      (SelectorBlock.port i = 0 → i.val = 0) := by decide +kernel
  refine ⟨by change 0 < 38; decide,rfl,fun i hi => hb ⟨i,hi⟩,fun _ _ _ => rfl,?_⟩
  intro f g he hf
  have h : (ends (SelectorBlock.outside a t x)).all (fun i => decide (i < 38)) = true := by
    cases a <;> cases t <;> cases x <;> decide +kernel
  exact (respects_congr (E := SelectorBlock.outside a t x)
    (fun i hi => he i (of_decide_eq_true (List.all_eq_true.mp h i hi)))).mp hf

def input := if rev then E.width+5 else E.width
def output := if rev then E.width else E.width+5

def close (g : Color ℕ) (i : ℕ) := if i = 0 then g (E.input rev) else g i

def add (r : ℕ) : Window where
  width := E.width+6
  port i := if i < r then E.port i else E.width+(i-r)
  allows g := E.allows (E.close rev g) ∧
    g (E.width+1) = g (E.width+2) ∧ g (E.width+3) = g (E.width+4) ∧ g (E.output rev) = g 0

theorem ready_add (hr : 0 < r) (h : E.Ready r) : (E.add rev r).Ready (r+6) := by
  have hw := h.positive
  refine ⟨by change 0 < E.width+6; omega,by simp [add,hr,h.pivot],?_,?_,?_⟩
  · intro i hi; simp only [add]
    split
    next hi' => have := h.pins i hi'; constructor <;> omega
    · constructor <;> omega
  · intro a
    have e : E.close rev (fun _ => a) = (fun _ => a) := by funext i; simp [close]
    exact ⟨e.symm ▸ h.flat a,rfl,rfl,rfl⟩
  · intro f g he hf
    change ∀ i < E.width+6, f i = g i at he
    have hi : E.input rev < E.width+6 := by unfold input; split <;> omega
    have ho : E.output rev < E.width+6 := by unfold output; split <;> omega
    obtain ⟨ha,h1,h2,h3⟩ := hf
    refine ⟨h.congr _ _ ?_ ha,?_,?_,?_⟩
    · intro i h'; unfold close; split <;> apply he <;> omega
    · rw [← he _ (by omega),← he _ (by omega)]; exact h1
    · rw [← he _ (by omega),← he _ (by omega)]; exact h2
    · rw [← he _ ho,← he 0 (by omega)]; exact h3

def extend (f : Color ℕ) (a : Bool) (i : ℕ) := if i < E.width then f i else a

theorem extend_old (h : E.Ready r) (f : Color ℕ) (hf : E.allows f) :
    (E.add rev r).allows (E.extend f (f 0)) := by
  have hw := h.positive
  have hi : E.width ≤ E.input rev := by unfold input; split <;> omega
  have ho : E.width ≤ E.output rev := by unfold output; split <;> omega
  refine ⟨h.congr _ _ ?_ hf,?_,?_,?_⟩
  · intro i h'
    by_cases hz : i = 0
    · simp [close,extend,hz,not_lt.mpr hi]
    simp [close,extend,hz,h']
  all_goals simp [extend,not_lt.mpr ho,hw]

def color (t : Color ℕ) (i : ℕ) :=
  if i = 0 then false else if i < E.width then t 30 else t (24+(i-E.width))

theorem color_read (hw : 0 < E.width) (t : Color ℕ) (i : ℕ) :
    E.color t (E.width+i) = t (24+i) := by
  simp [color,hw.ne']

theorem extend_new (h : E.Ready r) {k : ℕ} (hk : k < 24) (ho : k%2 = 1) :
    (E.add rev r).allows (E.color (ReadCell.paint rev k)) := by
  let t := ReadCell.paint rev k
  have hw := h.positive
  obtain ⟨_,_,_,ha,hb,hc,hd,_⟩ := ReadCell.active rev hk ho
  have hin : E.color t (E.input rev) = t 30 := by
    rw [show E.input rev = E.width+(if rev then 5 else 0) by cases rev <;> rfl,E.color_read hw]
    cases rev <;> exact ha.symm
  refine ⟨h.congr _ _ ?_ (h.flat (t 30)),?_,?_,?_⟩
  · intro i hi
    by_cases hi' : i = 0
    · subst i; exact hin.symm
    simp [close,color,hi,hi',t]
  · rw [E.color_read hw,E.color_read hw]; exact hc
  · rw [E.color_read hw,E.color_read hw]; exact hd
  · rw [show E.output rev = E.width+(if rev then 0 else 5) by cases rev <;> rfl,E.color_read hw]
    cases rev <;> exact hb

variable (C : ChordRing) (wide : 1 < C.r)

theorem retain (h : E.Ready C.r) (hc : E.Cuts C)
    {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+24) C.l (C.l+6) j c m) (hj : j < C.n) :
    ¬ (E.add rev C.r).Joined (C.grow rev wide) ((C.grow rev wide).physical j c m) := by
  intro joined
  apply hc j c m (C.old_pattern he hj).1
  intro f u hp hf hu
  obtain ⟨g,hg,hold,hpos,hnew⟩ := C.lift_old rev wide he hj u hu
  have hz := hold 0 C.many
  have hz' : f 0 = u 0 := by simpa only [h.pivot] using hp 0 C.many
  have hext (i : ℕ) (hi : i < C.r+6) : E.extend f (f 0) ((E.add rev C.r).port i) = g i := by
    simp only [add]
    by_cases ho : i < C.r
    · simp [ho,extend,(h.pins i ho).1,hold i ho,hp i ho]
    obtain ⟨k,rfl⟩ : ∃ k, i = C.r+k := ⟨i-C.r,by omega⟩
    simp [extend,hnew k (by omega),hz']
  obtain ⟨ha,hb⟩ := joined _ _ hext (E.extend_old rev h f hf) hg
  constructor
  · intro i hi
    have ht := ha i (by change i < E.width+6; omega)
    simpa only [extend,ite_eq_left hi,hz] using ht
  · intro i hi
    change ∀ i < C.r+6+(C.n+24), g i = g 0 at hb
    by_cases ho : i < C.r
    · rw [← hold i ho,hb i (by omega),hz]
    obtain ⟨k,rfl⟩ : ∃ k, i = C.r+k := ⟨i-C.r,by omega⟩
    rw [← hpos k (by omega),hb (C.pos k) (by unfold ChordRing.pos; omega),hz]

theorem cuts_add (h : E.Ready C.r) (hc : E.Cuts C)
    (S : ResponseSpec C) (hs : C.isolated S) : (E.add rev C.r).Cuts (C.grow rev wide) := by
  intro j c m he
  change ChordParity.Exit (C.n+24) C.l (C.l+6) j c m at he
  by_cases hj : j < C.n
  · exact E.retain rev C wide h hc he hj
  obtain ⟨k,hk,ho,rfl,rfl,hm,ht⟩ := C.new_pattern he (by omega)
  obtain ⟨g,hg,hz,hpin,hread,i,hi,hne⟩ := C.lift_new rev wide S hs hk ho hm ht
  intro joined
  have hext (i : ℕ) (hi : i < C.r+6) :
      E.color (ReadCell.paint rev k) ((E.add rev C.r).port i) = g i := by
    simp only [add]
    by_cases ho : i < C.r
    · rw [ite_eq_left ho]
      by_cases h0 : i = 0
      · subst i; rw [h.pivot,hz]; rfl
      have hn := mt (h.pins i ho).2 h0
      rw [color,ite_eq_right hn,ite_eq_left (h.pins i ho).1,hpin _ (by omega) ho]
    · obtain ⟨l,rfl⟩ : ∃ l, i = C.r+l := ⟨i-C.r,by omega⟩
      rw [ite_eq_right ho,Nat.add_sub_cancel_left,E.color_read h.positive,hread _ (by omega)]
  have ha := (joined _ _ hext (E.extend_new rev h hk ho) hg).2 i hi
  rw [hz,hne] at ha; contradiction

end SmithOdd.Hub.Window
