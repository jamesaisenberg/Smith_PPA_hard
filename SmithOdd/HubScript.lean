module
public import SmithOdd.HubScenario
public import SmithOdd.HubGridPoly
public import SmithOdd.ScriptPoly

/-! The logical answer requires a different public change, comparing
only declared coordinates. The script can use arbitrary natural names
for the variables. -/
@[expose] public section

namespace SmithOdd.Pairing.Script

open Schedule Cslib.Complexity Turing.MultiTapeTM

def Public (L : List Step) (i : ℕ) (v : Setting) :=
  ∃ P t R, L = P ++ t :: R ∧ i = P.length ∧ bit t = 0 ∧ Difference v t

def vars (L : List Step) := Grid.hiddenIds (targets L)

structure Instance where
  program : List Step
  valid : Valid program
  index : ℕ
  start : Setting
  zero : start 0 = false
  initial : Public program index start

namespace Instance
variable (I : Instance)

def Later (i : ℕ) (v : Setting) :=
  v 0 = false ∧ Public I.program i v ∧
    ¬ (i = I.index ∧ ∀ y ∈ vars I.program, v y = I.start y)

abbrev Answer := ℕ × List Bool
abbrev encAnswer := encProd encNat (encList encBool)

def pack (i : ℕ) (v : Setting) : Answer := (i,(vars I.program).map v)

structure Poly {α : Type} (enc : α ↪ List Bool) (F : α → Instance) : Prop where
  program : ComputableInPolyTime (fun x => (F x).program) enc encSteps
  index : ComputableInPolyTime (fun x => (F x).index) enc encNat
  start : ComputableInPolyTime (fun z : α × ℕ => (F z.1).start z.2)
    (encProd enc encNat) encBool

theorem public_iff {i : ℕ} {v : Setting} (hv : v 0 = false) :
    Grid.Public (blocks I.program) (events I.program) (targets I.program) i v ↔
      Public I.program i v := by
  have hj := I.valid.joins v hv
  constructor
  · rintro ⟨X,q,Y,he,rfl,ht,hc⟩
    obtain ⟨P,t,R,hp,hx,rfl⟩ := reflect he
    rw [hx,bit_at hp] at ht
    exact ⟨P,t,R,hp,hx,ht,(event_iff hp hj).mp hc⟩
  · rintro ⟨P,t,R,hp,rfl,ht,hc⟩
    obtain ⟨X,Y,he,hx⟩ := events_split P t R
    rw [← hp] at he
    exact ⟨X,_,Y,he,hx.symm,(bit_at hp).trans ht,(event_iff hp hj).mpr hc⟩

def scenario : Grid.Scenario where
  N := size I.program
  A := blocks I.program
  Q := events I.program
  t := targets I.program
  p := plan I.valid.nonempty
  verified := I.valid.checked
  index := I.index
  start := I.start
  zero := I.zero
  initial := (I.public_iff I.zero).mpr I.initial

theorem later_iff {i : ℕ} {v : Setting} : I.scenario.Later i v ↔ I.Later i v := by
  unfold Grid.Scenario.Later Later
  exact and_congr_right fun hz => and_congr (I.public_iff hz) Iff.rfl

end Instance
end SmithOdd.Pairing.Script
