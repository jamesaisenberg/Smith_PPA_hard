module
public import SmithOdd.HubOrientation

/-! Localize the crossed leg at the marked visit. The two framing
moves have already executed but the local instruction has yet to run. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function Tape

variable {n a e i j x u : ℕ} {W V U Z : Wiring} {s : Bank} {D : ℕ → Prop}
    {B : Address} {d : Bank} {g : Color ℕ} {q : Bool}

theorem crossed_through (h : Region n a e U) (hd : (ends Z).Perm (e :: labels a e))
    (hu : Inside a e u) (hc : Respects U (crossed 0 u g q)) (hz : Respects Z g) :
    g e = q := by
  let L := labels a e
  have hm : u ∈ L := mem_labels.mpr hu
  have hn := show L.Nodup from List.nodup_range.filter _
  have he : L.Perm (u :: L.erase u) := List.perm_cons_erase hm
  have h0 : u ≠ 0 := by unfold Inside at hu; omega
  have hp := parity_eq hc (h.perm.trans (.cons _ he))
  have hp' := parity_eq hz (hd.trans (.cons _ he))
  have hq : parity (crossed 0 u g q) (L.erase u) = parity g (L.erase u) := by
    unfold parity
    congr 1
    apply List.map_congr_left
    intro y hy
    have hne := show y ≠ u from fun heq => (List.Nodup.not_mem_erase hn) (heq ▸ hy)
    have hy0 := (mem_labels.mp (List.mem_of_mem_erase hy)).1
    simp [crossed,hne,show y ≠ 0 by omega]
  change crossed 0 u g q 0 = (crossed 0 u g q u ^^ parity (crossed 0 u g q) (L.erase u)) at hp
  change g e = (g u ^^ parity g (L.erase u)) at hp'
  simp [crossed,h0] at hp
  rw [hp',hp]
  change (q ^^ parity (crossed 0 u g q) (L.erase u) ^^ parity g (L.erase u)) = _
  rw [hq,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def redirect (B : Address) (i : ℕ) := detour (B i).1 (B i).2 true

structure Entered (n : ℕ) (D : ℕ → Prop) (B : Address) (s : Bank) (R : Wiring)
    (i u : ℕ) : Prop where
  active : D i
  view : View n D B s R (redirect B i)
  tie : partner (B i).1 R = (B i).2
  internal : Inside (B i).1 (B i).2 u

variable {T : Table} {P Q : List Event} {t : Event}

theorem Plan.interior (p : Plan n W D T B (P ++ t :: Q)) (h : Line n D B d) :
    let k := (batch B (beforeJobs T P t)).length + 2
    Entered n D B (middle T t (rev t)) (p.root.row k) (main t) (distinguished T t).1 := by
  let A := beforeJobs T P t
  let C := (main t,[distinguished T t])
  let X := warm W B T p.first
  let L := compile X (batch B A)
  let Y := L.foldl step X
  let i := main t
  let a := (B i).1
  let e := (B i).2
  let S := middle T t (rev t)
  have hh := p.coherent.split.2.1
  have hi := hh.atMain
  have hY : Ready n D B S Y := (p.coherent.before.run p.start).2
  have hr := hY.region i hi
  have hs := hY.store i hi
  have hd := hr.separate hY.cover hY.pivot hs
  have hl : legalWord (S i) C.2 = true := by
    simp only [S,C,i,middle,update_self]
    exact (hh.routes.transition (rev t)).1
  have hx : p.root.row ((batch B A).length+2) = entry Y a e := by
    have hlen : L.length = (batch B A).length := compile_length _ _
    rw [Plan.root,p.closes.row,code,split_event,batch_append,batch_append,compile_append,
      compile_append,List.append_assoc,← hlen]
    change stateAt X (L ++ (compile Y (batch B [C]) ++ _)) (L.length+2) = _
    rw [at_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    have hh' : 2 ≤ (compile Y (batch B [C])).length := by simp [batch,call]
    rw [at_left hh']
    have hm : batch B [C] = visit a e C.2 := by simp [batch,call,a,e,C,i]
    rw [hm,(visit_local hs hY.cover hr.sparse hY.pivot rfl hd hl).1]
    simp only [entry,a,hs.start hr.sparse]
    rfl
  have hm := Moved.enter hr hY.cover hY.pivot hs
  have hv := h.detour_view hY hi hr hm
  rw [update_eq_self] at hv
  have hu : Inside a e (distinguished T t).1 := by
    have hn : legal (S i) (distinguished T t) = true :=
      (Bool.and_eq_true _ _).mp hl |>.1
    have hne : (distinguished T t).1 ≠ 0 := by simp [legal] at hn; tauto
    exact ((hr.span _).mp (legal_mem hn).1).resolve_left hne
  dsimp only
  rw [hx]
  exact ⟨hi,hv,hm.turn,hu⟩

namespace Entered

variable (h : Entered n D B s W i u) (l : Line n D B d)

include h l

theorem bounds : 1 < u ∧ u < n-2 := by
  have h1 := l.span i h.active
  have h2 := h.internal
  unfold Inside at h2
  omega

theorem tie_color (hc : Respects W (crossed 0 u g q)) : g (B i).1 = g (B i).2 := by
  have h1 := l.span i h.active
  have h2 := h.internal
  unfold Inside at h2
  have hh := follow_color hc (B i).1
  rw [h.tie] at hh
  simpa [crossed,show (B i).1 ≠ 0 by omega,show (B i).2 ≠ 0 by omega,
    show (B i).1 ≠ u by omega,show (B i).2 ≠ u by omega] using hh

theorem main_color (hc : Respects W (crossed 0 u g q)) :
    Respects (s i) (crossed 0 u g q) := by
  have ha := l.span i h.active
  have hh := Stores.respects (h.view.store i h.active) (h.view.region i h.active).sparse hc
  have hx : redirect B i (B i).1 = 0 := by
    simp [redirect,detour,show (B i).1 ≠ (B i).2 by omega]
  have he : pull 0 (crossed 0 u g q) = crossed 0 u g q := by
    funext x; simp [pull]
  rw [hx,he] at hh
  exact hh

theorem finish_color (hc : Respects W (crossed 0 u g q)) :
    g (redirect B i (n-2)) = g (n-1) := by
  have ha := l.span i h.active
  have hn := l.width
  have hu := h.bounds l
  have hh := follow_color hc (redirect B i (n-2))
  rw [h.view.finish] at hh
  have he : redirect B i (n-2) = 1 ∨ redirect B i (n-2) = n-2 := by
    unfold redirect detour
    split_ifs <;> first | tauto | omega
  simpa [crossed,show n-1 ≠ 0 by omega,show n-1 ≠ u by omega,
    show redirect B i (n-2) ≠ 0 by omega,show redirect B i (n-2) ≠ u by omega] using hh

theorem other_color (hc : Respects W (crossed 0 u g q)) (hj : D j) (hne : j ≠ i) :
    Respects (s j) (pull (redirect B i (B j).1) g) := by
  have hs := l.span j hj
  have ht := l.span i h.active
  have hh := l.apart j i hj h.active hne
  have hu := h.internal
  unfold Inside at hu
  apply (respects_congr _).mpr
    (Stores.respects (h.view.store j hj) (h.view.region j hj).sparse hc)
  intro x hx
  have hmem := ((h.view.region j hj).span _).mp hx
  have hx' : localName (redirect B i (B j).1) x = x ∧ x ≠ 0 ∨
      localName (redirect B i (B j).1) x = 1 ∨ localName (redirect B i (B j).1) x = (B j).1 := by
    unfold localName redirect detour
    split_ifs <;> first | tauto | omega
  simp [pull,crossed,show localName (redirect B i (B j).1) x ≠ 0 by omega,
    show localName (redirect B i (B j).1) x ≠ u by omega]

theorem end_color (hc : Respects W (crossed 0 u g q)) (hj : D j) (hne : j ≠ i)
    (hd : Respects (d j) g) : g (B j).2 = g (redirect B i (B j).1) := by
  have he := endpoints_eq (h.view.region j hj) (l.data j hj) (h.other_color l hc hj hne)
    (l.local_data hj hd _)
  have hs := l.span j hj
  simpa [pull,localName,show (B j).2 ≠ 0 by omega] using he.symm

theorem main_end (hc : Respects W (crossed 0 u g q)) (hd : Respects (d i) g) :
    g (B i).2 = q :=
  crossed_through (h.view.region i h.active) (l.data i h.active) h.internal
    (h.main_color l hc) hd

end Entered
end SmithOdd.Pairing.Schedule
