module
public import SmithOdd.HubBinding

/-! Compile the marked instructions in a plan. The only answers are
the logical changes at events with zero target. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

def labels (A : Block.ArraySpec) (Q : List Event) :=
  marks address (Block.table A) Q

def bank (A : Block.ArraySpec) (Q : List Event) (t : Keys) :=
  assign (Block.rows A) (key (labels A Q) t)

def Public (A : Block.ArraySpec) (Q : List Event) (t : Keys) (i : ℕ) (v : Setting) :=
  ∃ P q R, Q = P ++ q :: R ∧ i = P.length ∧ t.getD i 0 = 0 ∧
    changed (Block.judgeAt A v) (Block.table A) q

variable {N i j x y k : ℕ} {m t : Keys} {A : Block.ArraySpec}
    {P Q R : List Event} {q : Event} {p : GridPlan N A Q}

namespace ValidTargets
variable (h : ValidTargets N A Q t)
include h

theorem ids : Targets (labels A Q) t :=
  targets _ _ h.length h.distinct

theorem listed_bank : Listed N (bank A Q t) (children (labels A Q) t) :=
  h.listed.assign _

theorem present (hy : y ∈ children (labels A Q) t) : 0 < (occ N (bank A Q t) y).length := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,hh⟩ := h.used _ hu
  obtain ⟨x,hx⟩ := touch_of_used hh
  have ho : x ∈ occ N (Block.rows A) u := occ_mem.mpr ⟨j,hj,hx⟩
  exact List.length_pos_of_mem (occ_assign ho _)

end ValidTargets

namespace Verified
variable (h : Verified p t)

def memory : Hub.Memory where
  root := p.root
  children := children (labels A Q) t
  fixed := fixed N (bank A Q t)
  occ := occ N (bank A Q t)
  mode := mode (labels A Q) Q
  distinct := (List.nodup_cons.mp h.ids.nodup).2
  hidden _ hy := p.hidden (h.ids.child hy)
  present _ hy := h.present hy
  coverage := coverage h.listed_bank h.ids.nodup

theorem assigned : Assigned N (bank A Q t) h.memory :=
  ⟨rfl,rfl,h.listed_bank⟩

theorem placement (b : Setting) (hy : y ∈ h.memory.children) :
    ∃ P q R, Q = P ++ q :: R ∧
      y = marker address (beforeJobs (Block.table A) P q) ∧
      Placed h.memory y b (width N) (domain N) address (middle (Block.table A) q (rev q))
        (main q) (distinguished (Block.table A) q).1 := by
  obtain ⟨P,q,R,he,hk⟩ := marks_mem.mp (h.ids.child hy)
  have hn := (is_child h.ids he).mp (hk ▸ hy)
  have hs := h.safe _ _ _ he hn
  have hi : P.length < (labels A Q).length := by simp [labels,marks_length,he]
  have ht : P.length < t.length := by rw [← h.ids.length]; exact hi
  have hi' : P.length < (marks address (Block.table A) Q).length := hi
  have hu : t.getD P.length 0 ∈ hiddenIds t := hidden_mem.mpr ⟨by
    simp [List.getD_eq_getElem?_getD,ht],hn⟩
  have hkey : key (labels A Q) t (t.getD P.length 0) = y := by
    rw [h.ids.key_at hi hn,hk,← mark_at address (Block.table A) he,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    rfl
  have hm : h.memory.mode y = direction (main q) := by
    rw [hk]
    exact mode_at _ _ he
  refine ⟨P,q,R,he,hk,⟨?_⟩⟩
  intro L x S ho
  have hx : x ∈ occ N (bank A Q t) (key (labels A Q) t (t.getD P.length 0)) := by
    rw [hkey,← h.assigned.occ,ho]
    simp
  obtain ⟨j,hj,hx'⟩ := h.ids.touch hu hx
  refine ⟨j,_,_,?_,h.assigned.wire hy ho hj hx'.inside.1 b⟩
  rw [hm]
  exact hx'.read hs hj _ _

theorem checked (b : Setting) :
    Checked p h.memory b (data (bank A Q t) (value b)) := by
  let v := logical (labels A Q) t b
  have hv : v 0 = false := logical_zero _ _ _
  exact ⟨rfl,line _ _ _,Block.sound N A v,h.correct v hv,h.assigned.supplies b,
    h.beginFalse v hv,h.endFalse v hv,fun _ => h.placement b⟩

def machine : Machine where
  n := width N
  W := initial N
  domain := domain N
  routes := Block.table A
  addresses := address
  events := Q
  plan := p
  memory := h.memory
  data b := data (bank A Q t) (value b)
  checked := h.checked

theorem change_iff {b : Setting} :
    h.machine.Change k b ↔ ∃ P q R, Q = P ++ q :: R ∧
      k = marker address (beforeJobs (Block.table A) P q) ∧ t.getD P.length 0 = 0 ∧
      changed (Block.judgeAt A (logical (labels A Q) t b)) (Block.table A) q := by
  constructor
  · rintro ⟨hn,_,P,q,R,he,hk,hc⟩
    change k = _ at hk
    refine ⟨P,q,R,he,hk,?_,hc⟩
    by_contra ht
    exact hn (hk.symm ▸ (is_child h.ids he).mpr ht)
  · rintro ⟨P,q,R,he,hk,ht,hc⟩
    refine ⟨?_,rfl,P,q,R,he,hk,hc⟩
    rw [hk]
    exact fun hm => (is_child h.ids he).mp hm ht

theorem readback {b : Setting} (hc : h.machine.Change k b) :
    Public A Q t ((labels A Q).idxOf k) (recover t (h.machine.report k b).2) ∧
      (labels A Q).getD ((labels A Q).idxOf k) 0 = k := by
  obtain ⟨P,q,R,he,rfl,ht,hc⟩ := h.change_iff.mp hc
  change Public _ _ _ _ (recover _ (false :: (children _ _).map b)) ∧ _
  rw [h.ids.decode,labels,mark_idx _ _ he,mark_at _ _ he]
  exact ⟨⟨P,q,R,he,rfl,ht,hc⟩,rfl⟩

theorem public_change {b : Setting} (hc : Public A Q t i (logical (labels A Q) t b)) :
    h.machine.Change ((labels A Q).getD i 0) b := by
  obtain ⟨P,q,R,he,rfl,ht,hc⟩ := hc
  exact h.change_iff.mpr ⟨P,q,R,he,mark_at _ _ he,ht,hc⟩

theorem different {b c : Setting} {l : ℕ} (hc : h.machine.Change k b) (hd : h.machine.Change l c) :
    (k = l ∧ ∀ y ∈ h.memory.children, b y = c y) ↔
      (labels A Q).idxOf k = (labels A Q).idxOf l ∧
        recover t (h.machine.report k b).2 = recover t (h.machine.report l c).2 := by
  change (k = l ∧ ∀ y ∈ children _ _, b y = c y) ↔ _ ∧
    recover _ (false :: (children _ _).map b) = recover _ (false :: (children _ _).map c)
  rw [h.ids.decode,h.ids.decode,h.ids.same]
  apply and_congr_left
  intro _
  exact ⟨fun he => by rw [he],fun he => by rw [← (h.readback hc).2,he,(h.readback hd).2]⟩

end Verified
end SmithOdd.Pairing.Schedule.Grid
