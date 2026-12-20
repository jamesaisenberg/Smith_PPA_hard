module
public import SmithOdd.HubCompiled

/-! Launch a verified plan on any designated public change. Logical
answers compare exactly the declared variables, ignoring any extra
values of an assignment on undeclared names. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

structure Scenario where
  N : ℕ
  A : Block.ArraySpec
  Q : List Event
  t : Keys
  p : GridPlan N A Q
  verified : Verified p t
  index : ℕ
  start : Setting
  zero : start 0 = false
  initial : Public A Q t index start

variable {N i j k : ℕ} {m t : Keys} {A : Block.ArraySpec}
    {P Q R : List Event} {q : Event} {p : GridPlan N A Q} {v w : Setting}

theorem Public.bound (h : Public A Q t i v) : i < (labels A Q).length := by
  obtain ⟨P,q,R,hQ,rfl,_⟩ := h
  simp [labels,marks_length,hQ]

theorem Verified.congr_public (h : Verified p t) (he : ∀ y ∈ 0 :: t, v y = w y)
    (hc : Public A Q t i v) : Public A Q t i w := by
  have hp (L : Keys) (hl : Prepared (domain N) (Block.table A) L) :
      listPass (Block.judgeAt A v) (Block.table A) L ↔
        listPass (Block.judgeAt A w) (Block.table A) L := by
    unfold listPass
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have hx := h.listed j (hl.domain _ hj)
    simp only [Block.judgeAt,judge,data,he _ hx.1,he _ hx.2.1,he _ hx.2.2]
  obtain ⟨P,q,R,hQ,rfl,ht,hc⟩ := hc
  refine ⟨P,q,R,hQ,rfl,ht,?_⟩
  subst Q
  have hs := p.coherent
  have hz := hs.split.2.1
  rwa [changed,← hp _ hz.before,← hp _ hz.after]

theorem Verified.from_logical (h : Verified p t) (hv : v 0 = false) (hc : Public A Q t i v) :
    h.machine.Change ((labels A Q).getD i 0) (encode (labels A Q) t v) :=
  h.public_change (h.congr_public (fun _ hy => (h.ids.encoded v hv hy).symm) hc)

theorem Targets.same_bits (h : Targets m t) {b : Setting} (w : Setting) :
    (∀ y ∈ children m t, b y = encode m t w y) ↔
      ∀ x ∈ hiddenIds t, logical m t b x = w x := by
  constructor
  · intro hh x hx
    rw [(h.same.mp hh)]
    rw [h.on_bit _ hx,encode,h.back hx,Bool.not_not]
  intro hh y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [encode,h.back hx,← hh _ hx,h.on_bit _ hx,Bool.not_not]

namespace Scenario
variable (S : Scenario)

def marks := labels S.A S.Q
def slot := S.marks.getD S.index 0
def bits := encode S.marks S.t S.start

def Later (i : ℕ) (v : Setting) :=
  v 0 = false ∧ Public S.A S.Q S.t i v ∧
    ¬ (i = S.index ∧ ∀ y ∈ hiddenIds S.t, v y = S.start y)

theorem change : S.verified.machine.Change S.slot S.bits :=
  S.verified.from_logical S.zero S.initial

theorem sound {b : Setting} (hc : S.verified.machine.Change k b)
    (hn : ¬(k = S.slot ∧ ∀ y ∈ S.verified.memory.children, b y = S.bits y)) :
    S.Later (S.marks.idxOf k) (recover S.t (S.verified.machine.report k b).2) := by
  obtain ⟨hp,hk⟩ := S.verified.readback hc
  refine ⟨by simp [recover],hp,?_⟩
  rintro ⟨he,hs⟩
  change S.marks.getD (S.marks.idxOf k) 0 = k at hk
  rw [he] at hk
  apply hn
  refine ⟨hk.symm,(S.verified.ids.same_bits S.start).mpr ?_⟩
  rw [← S.verified.ids.decode b]
  exact hs

theorem complete (h : S.Later i v) :
    ∃ k b, S.verified.machine.Change k b ∧
      ¬(k = S.slot ∧ ∀ y ∈ S.verified.memory.children, b y = S.bits y) := by
  obtain ⟨hv,hc,hn⟩ := h
  refine ⟨_,_,S.verified.from_logical hv hc,?_⟩
  rintro ⟨he,hs⟩
  apply hn
  constructor
  · change (labels S.A S.Q).getD i 0 = (labels S.A S.Q).getD S.index 0 at he
    have hi := hc.bound
    have hj := S.initial.bound
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.getD_some] at he
    exact S.verified.ids.unique.getElem_inj_iff.mp he
  · intro x hx
    have he := (S.verified.ids.same_bits S.start).mp hs x hx
    rw [S.verified.ids.encoded _ hv (List.mem_cons_of_mem _ (hidden_mem.mp hx).1)] at he
    exact he

end Scenario

abbrev Family (α : Type) := α → Scenario

namespace Family
variable {α : Type} (F : Family α)

def run : Run α where
  machine x := (F x).verified.machine
  slot x := (F x).slot
  bits x := (F x).bits
  change x := (F x).change

theorem sound (x : α) (r : Hub.Report) (hr : (run F).Other x r) :
    (F x).Later ((F x).marks.idxOf r.1.2) (recover (F x).t r.2) := by
  obtain ⟨k,b,hc,hn,rfl⟩ := hr
  exact (F x).sound hc hn

theorem complete (x : α) (h : (F x).Later i v) : ∃ r, (run F).Other x r := by
  obtain ⟨k,b,hc,hn⟩ := (F x).complete h
  exact ⟨_,k,b,hc,hn,rfl⟩

end Family
end SmithOdd.Pairing.Schedule.Grid
