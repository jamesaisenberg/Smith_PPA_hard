module
public import SmithOdd.Block
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives


/-! Uniform generation of the test, choice and write command lists. -/
@[expose] public section
namespace SmithOdd.Pairing.Block
open Network Tape Schedule Hub Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encLit := encProd encNat encBool
abbrev encKind := encProd encBool encBool
abbrev encSpec := encProd encKind (encProd encLit (encProd encLit encLit))
abbrev encSigns := encProd encBool (encProd encBool encBool)
abbrev encSpecs := encList encSpec
abbrev encIds := encProd encNat (encProd encNat encNat)

variable {α : Type} {enc : α ↪ List Bool} {c : α → Spec} {a : α → ℕ} {A : α → ArraySpec}
def Poly (enc : α ↪ List Bool) (A : α → ArraySpec) :=
  ComputableInPolyTime (fun z : α × ℕ => A z.1 z.2) (encProd enc encNat) encSpec

theorem ids_poly (h : ComputableInPolyTime c enc encSpec) :
    ComputableInPolyTime (fun x => ids (c x)) enc encIds :=
  h.snd'.fst'.fst'.prod (h.snd'.snd'.fst'.fst'.prod h.snd'.snd'.snd'.fst')

theorem signs_poly (h : ComputableInPolyTime c enc encSpec) :
    ComputableInPolyTime (fun x => signs (c x)) enc encSigns :=
  h.snd'.fst'.snd'.prod (h.snd'.snd'.fst'.snd'.prod h.snd'.snd'.snd'.snd')

theorem put_eq (a : ℕ) (c : Spec) :
    run a c = relocate (Tile.offset a) (relocate (Tile.flip (signs c)) (template c.1)) := by
  simp only [run,Tile.put,relocate,base,left,right,center,Tile.translate,Tile.label]

theorem run_poly (ha : ComputableInPolyTime a enc encNat) (hc : ComputableInPolyTime c enc encSpec) :
    ComputableInPolyTime (fun x => run (a x) (c x)) enc encRoutes := by
  have h := (ComputableInPolyTime.of_finite (fun p : Kind × Tile.Signs =>
      relocate (Tile.flip p.2) (template p.1)) (encIn := encProd encKind encSigns)
      (encOut := encRoutes)).comp (hc.fst'.prod (signs_poly hc))
  have hn : Names enc (fun x => Tile.offset (a x)) := by
    have hi := ComputableInPolyTime.snd enc encNat
    exact ite_decide (hi.decide_eq' (.const 0)) (.const 0)
      ((ha.comp (.fst _ _)).binary_add' hi)
  simp_rw [put_eq]
  exact (rename_poly hn h.fst').prod ((rename_poly hn h.snd'.fst').prod
    (((lookup hn .id' h.snd'.snd'.fst'.fst').prod (lookup hn .id' h.snd'.snd'.fst'.snd')).prod
      (rename_poly hn h.snd'.snd'.snd')))

theorem table_poly (h : Poly enc A) : TablePoly enc (fun x => table (A x)) := by
  apply run_poly _ h
  exact (ComputableInPolyTime.const 2).binary_add' ((ComputableInPolyTime.const 24).binary_mul'
    (.snd enc encNat))

def atSlot (L : List Spec) (i : ℕ) : Spec := L.getD i (test,(0,true),(0,true),(0,true))

theorem slots_poly {L : α → List Spec} (h : ComputableInPolyTime L enc encSpecs) :
    Poly enc (fun x => atSlot (L x)) := getBinary (h.comp (.fst _ _)) (.snd _ _) _

end SmithOdd.Pairing.Block
