module
public import SmithOdd.LeafRing

/-! Passivity of the inserted ring. The label of terminal zero denotes
the parent here. The omission flag is the complement of the stored bit. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure ResponseSpec (C : ChordRing) where
  target : Bool → Pairing.Wiring
  project : Bool → ℕ → ℕ
  bound : ∀ b i, i < C.n → project b i < C.r
  terminal : ∀ b i, i ∈ ends (target b) → i < C.r
  realizes : ∀ b f, Respects (C.physical 0 false (Ring.alt b)) f ↔
    Respects (target b) f ∧ ∀ i < C.n, f (C.r+i) = f (project b i)

def ChordRing.baseResponse : ResponseSpec ChordRing.base where
  target b := ChordCore.target (!b)
  project b := ChordChild.project (!b)
  bound b i hi := ChordChild.project_bound _ ⟨i,hi⟩
  terminal := by
    intro b i hi
    change i < 14
    cases b <;> simp [ChordCore.target,signal,ends] at hi <;> omega
  realizes b f := by
    rw [ChordRing.base_physical]
    have h := ChordChild.passive_iff (!b) f
    rw [Bool.not_not] at h
    exact h

namespace Site
variable {D : Scheme} {C : ChordRing} (A : Site D C)

theorem part (v : Bool) (f : Color ℕ) :
    A.raw.Part A.y A.assembly.W v f ↔
      Respects (C.physical 0 false (Ring.alt v)) (f ∘ A.label) := by
  have h := Mode.passive_iff (b := v) (f := f ∘ A.raw.B.pos A.y)
    (A.raw.B.long A.y (A.raw.B.child A.child)) (A.raw.B.even A.y (A.raw.B.child A.child))
  change Respects (Tape.rename A.label (C.chord :: C.body)) f ∧
    f (A.raw.B.pos A.y 0) = f (A.raw.B.parent A.y) ∧ Ring.Uniform _ id _ (f ∘ A.raw.B.pos A.y) ↔ _
  rw [Tape.rename_respects,← h,Mode.OnRing,A.len,ChordRing.physical,respects_append,
    respects_append,ChordRing.cycle_iff]
  have hz := (A.socket C.many).trans A.entry
  have hr : A.label C.r = A.shape.board.pos A.y 0 := A.loc 0
  have hem : Respects [] (f ∘ A.label) := by simp [Respects]
  simp only [Move.bits,ite_true,Bool.false_eq_true,ite_false,beq_self_eq_true,
    ChordRing.chord,respects_cons,hem,and_true,Function.comp_apply,hz,hr,loc]
  change _ ∧ f (A.shape.board.pos A.y 0) = f (A.shape.board.parent A.y) ∧
    (∀ i < C.n, Ring.alt v i = false → f (A.shape.board.pos A.y i) =
      f (A.shape.board.pos A.y (if i + 1 = C.n then 0 else i + 1))) ↔ _
  rw [eq_comm (a := f (A.shape.board.pos A.y 0))]
  tauto

variable (S : ResponseSpec C)

def Matches (A : Site D C) (S : ResponseSpec C) :=
  ∀ v f, Respects (S.target v) (f ∘ A.pin) ↔ D.interfaceAt A.y A.K v f

theorem response (v : Bool) (f : Color ℕ) :
    A.raw.Part A.y A.assembly.W v f ↔ Respects (S.target v) (f ∘ A.pin) ∧
      ∀ i < C.n, f (A.raw.B.pos A.y i) = f (A.pin (S.project v i)) := by
  rw [A.part,S.realizes]
  have he (i : ℕ) (hi : i ∈ ends (S.target v)) :
      (f ∘ A.label) i = (f ∘ A.pin) i := congrArg f (A.socket (S.terminal v i hi))
  refine and_congr ⟨fun h => Raw.agree_on_ends h (fun i hi => (he i hi).symm),
    fun h => Raw.agree_on_ends h he⟩ ?_
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  rw [Function.comp_apply,Function.comp_apply,A.loc,A.socket (S.bound v i hi)]
  rfl

theorem compatible (h : A.Matches S) : A.assembly.Compatible := by
  change A.raw.Passive A.y A.assembly.W (D.interfaceAt A.y A.K)
  constructor
  · intro v f hf
    exact (h v f).mp ((A.response S v f).mp hf).1
  · intro v f hf
    obtain ⟨g,hg,ha⟩ := A.raw.fill _ A.child f (fun i => f (A.pin (S.project v i)))
    refine ⟨g,(A.response S v g).mpr ⟨Raw.agree_on_ends ((h v f).mpr hf) ?_,?_⟩,hg⟩
    · intro i hi; exact hg _ (A.outside (S.terminal v i hi))
    · intro i hi
      rw [ha i (A.len.symm ▸ hi),hg _ (A.outside (S.bound v i hi))]
  · intro v f c hf hc i hi
    rw [A.len] at hi
    exact (((A.response S v f).mp hf).2 i hi).trans (hc _ (A.outside (S.bound v i hi)))

/-- The six terminals refer to the negated literal. The order swaps
contacts 3,5 and 4,6 in zero-based terminal numbering. -/
def permute (i : ℕ) := [0,1,2,5,6,3,4,7][i]?.getD 0

theorem single {M : Memory} (B : Site M.scheme ChordRing.base)
    (hn : (M.occ B.y).length = 1)
    (hp : ∀ i < 8, B.pin i = M.scheme.name B.y (permute i))
    (hk : B.K = [(B.pin 8,B.pin 9),(B.pin 10,B.pin 11),(B.pin 12,B.pin 13)]) :
    B.Matches ChordRing.baseResponse := by
  intro v f
  have hy : B.y ∈ M.children := B.assembly.child
  change Respects (ChordCore.target (!v)) (f ∘ B.pin) ↔
    Respects ((M.word B.y).row ((M.word B.y).endIndex v)) (f ∘ M.scheme.name B.y) ∧
      Respects B.K f
  rw [M.child_word hy,Store.endpoint,hn,hk]
  have hem (g : Color ℕ) : Respects [] g := by simp [Respects]
  have he : ∀ v, Store.entries (List.range 1) v = signal 2 v := by
    intro v; cases v <;> rfl
  rw [he]
  have hpin : B.pin 0 = M.scheme.name B.y 0 ∧ B.pin 1 = M.scheme.name B.y 1 ∧
      B.pin 2 = M.scheme.name B.y 2 ∧ B.pin 3 = M.scheme.name B.y 5 ∧
      B.pin 4 = M.scheme.name B.y 6 ∧ B.pin 5 = M.scheme.name B.y 3 ∧
      B.pin 6 = M.scheme.name B.y 4 ∧ B.pin 7 = M.scheme.name B.y 7 :=
    ⟨hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),hp 3 (by decide),
     hp 4 (by decide),hp 5 (by decide),hp 6 (by decide),hp 7 (by decide)⟩
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hpin
  cases v <;> simp [ChordCore.target,signal,respects_cons,hem,h0,h1,h2,h3,h4,h5,h6,h7] <;> grind

end Site
end SmithOdd.Hub
