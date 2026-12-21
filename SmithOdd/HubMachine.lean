module
public import SmithOdd.HubOutcome
public import SmithOdd.MemoryPoly

/-! A reduction from finding a second public change to odd SMITH.
The constructor provides local data, interval checks and an initial
public event. No hypothesis refers to a Hamiltonian cycle. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Setting := ℕ → Bool

structure Machine where
  n : ℕ
  W : Wiring
  domain : ℕ → Prop
  routes : Table
  addresses : Address
  events : List Event
  plan : Plan n W domain routes addresses events
  memory : Hub.Memory
  data : Setting → Bank
  checked : ∀ b, Checked plan memory b (data b)

namespace Machine

variable (C : Machine) {b : Setting} {k : ℕ}

def Change (k : ℕ) (b : Setting) :=
  k ∉ C.memory.children ∧ publicMove C.addresses C.routes C.events
    (judge C.addresses (C.data b)) ⟨0,k⟩

def report (k : ℕ) (b : Setting) : Hub.Report :=
  ((0,k),false :: C.memory.children.map b)

theorem root : C.memory.root = C.plan.root := (C.checked (fun _ => false)).root

theorem valid (hc : C.Change k b) : Hub.Move.Valid ⟨0,k⟩ C.memory.scheme.shape.board := by
  obtain ⟨P,t,R,he,hk,_⟩ := hc.2.2
  have hm : k ∈ marks C.addresses C.routes C.events := marks_mem.mpr ⟨P,t,R,he,hk⟩
  obtain ⟨i,hi,hpos⟩ := C.plan.hidden hm
  refine ⟨⟨C.memory.scheme.shape.board.root,?_,fun _ => rfl,fun _ => hc.1⟩,.inr ?_⟩
  · change k < (C.memory.word 0).size
    rw [C.memory.root_word,C.root,hpos,Hub.Word.size,ringSize]
    omega
  · change k % 2 = 1
    omega

theorem accepted (hc : C.Change k b) : C.memory.scheme.build.Accept ⟨0,k⟩ b :=
  ((C.checked b).classify (C.valid hc)).mpr hc.2

theorem recover {m : Hub.Move} (hv : m.Valid C.memory.scheme.shape.board)
    (ha : C.memory.scheme.build.Accept m b) : m.ring = 0 ∧ C.Change m.slot b := by
  have hc := ((C.checked b).classify hv).mp ha
  have hh : (⟨0,m.slot⟩ : Hub.Move) = m := by cases m; simp_all [publicMove]
  exact ⟨hc.1,hv.1.2.2.2 hc.1,hh.symm ▸ hc⟩

theorem readback (hc : C.Change k b) :
    Hub.Move.report ⟨0,k⟩ C.memory.scheme.shape.board b = C.report k b := by
  obtain ⟨P,t,R,_,hk,_⟩ := hc.2.2
  have hn : k ≠ 0 := by change k = _ at hk; unfold marker at hk; omega
  unfold Hub.Move.report report
  congr 1
  change ((0 :: C.memory.children).map _) = _
  rw [List.map_cons]
  congr 1
  · simp [Hub.Move.atRing,hn]
  · apply List.map_congr_left
    intro i hi
    have hne := C.memory.scheme.child_ne hi
    simp [Hub.Move.atRing,hne]

theorem report_eq {j : ℕ} {c : Setting} :
    C.report k b = C.report j c ↔ k = j ∧ ∀ i ∈ C.memory.children, b i = c i := by
  simp [report,List.map_inj_left]

end Machine

structure Run (α : Type) where
  machine : α → Machine
  slot : α → ℕ
  bits : α → Setting
  change : ∀ x, (machine x).Change (slot x) (bits x)

namespace Run

variable {α : Type} {enc : α ↪ List Bool} (C : Run α)

def assembly : Hub.Assembly α where
  data x := (C.machine x).memory.scheme.build
  placed x := (C.machine x).memory.scheme.isolated.toRouted.toWellPlaced
  start x := ⟨0,C.slot x⟩
  bits := C.bits
  valid x := (C.machine x).valid (C.change x)
  accepted x := (C.machine x).accepted (C.change x)

def Other (x : α) (r : Hub.Report) :=
  ∃ k b, (C.machine x).Change k b ∧
    ¬ (k = C.slot x ∧ ∀ i ∈ (C.machine x).memory.children, b i = C.bits x i) ∧
    r = (C.machine x).report k b

theorem other_iff (x : α) (r : Hub.Report) : C.assembly.Answer x r ↔ C.Other x r := by
  let M := C.machine x
  change (r ≠ Hub.Move.report ⟨0,C.slot x⟩ M.memory.scheme.shape.board (C.bits x) ∧
    ∃ m b, m.Valid M.memory.scheme.shape.board ∧ M.memory.scheme.build.Accept m b ∧
      r = m.report M.memory.scheme.shape.board b) ↔ _
  rw [M.readback (C.change x)]
  constructor
  · rintro ⟨hne,⟨a,k⟩,b,hv,ha,rfl⟩
    obtain ⟨he,hc⟩ := M.recover hv ha
    change a = 0 at he
    subst a
    change M.Change k b at hc
    rw [M.readback hc] at hne
    exact ⟨k,b,hc,fun h => hne (M.report_eq.mpr h),M.readback hc⟩
  · rintro ⟨k,b,hc,hne,rfl⟩
    exact ⟨fun h => hne (M.report_eq.mp h),⟨0,k⟩,b,M.valid hc,M.accepted hc,(M.readback hc).symm⟩

structure Poly (enc : α ↪ List Bool) (C : Run α) : Prop where
  machine : Hub.Memory.Poly enc (fun x => (C.machine x).memory)
  slot : ComputableInPolyTime C.slot enc encNat
  bits : ComputableInPolyTime (fun z : α × ℕ => C.bits z.1 z.2) (encProd enc encNat) encBool

theorem efficient (h : C.Poly enc) : C.assembly.Poly enc :=
  ⟨h.machine.build,(ComputableInPolyTime.const 0).prod h.slot,h.bits⟩

def Search (x : α) (w : List Bool) := ∃ r, C.Other x r ∧ w = Hub.encReport r

theorem reduction (h : C.Poly enc) : SearchReducible enc encSMITH C.Search SMITH_odd := by
  have he : C.Search = C.assembly.Search := by
    funext x w
    simp only [Search,Hub.Assembly.Search,other_iff]
  rw [he]
  exact C.assembly.reduction (C.efficient h)

end Run
end SmithOdd.Pairing.Schedule
