module

public import EdgeCount
public import Mathlib.Data.List.GetD

@[expose] public section
/-! A growing family of genuine normalized inputs. The zero name and
the name beginning with one propose each other and no other neighbor. -/
namespace SmithOdd.Short.Geometry
open Cslib.Complexity Undirected Short.Tape

def wide (k : ℕ) : Input := (k+1, ([], []), ([(.const true, [])],[k+1]))

theorem wide_known (k : ℕ) : known (wide k) = true := by
  let Z := zeroVertex (k+1)
  let U := true :: zeroVertex k
  have hf (w : Name) : fstN (wide k,w) = Z := by
    change padBits (k+1) [] = _
    simp [padBits,Z]
  have hs (w : Name) (hw : w.length = k+1) : sndN (wide k,w) = U := by
    change padBits (k+1) [(w ++ [true]).getD (k+1) false] = U
    rw [List.getD_append_right _ _ _ _ hw.le,hw,Nat.sub_self]
    simp [padBits,U]
  have hn : Z ≠ U := by simp [Z,U,zeroVertex,List.replicate_succ]
  have hl : Z.length = k+1 := length_zeroVertex _
  change hasOddDegree fstN sndN (wide k) Z = true
  simp only [hasOddDegree,hf,hs Z hl]
  simp [undirectedEdge,hf,hs Z hl,hn,Ne.symm hn]

theorem growing (M : Networks) (k : ℕ) :
    k < Tape.size M (Undirected.normalize (wide k)) := by
  rw [Undirected.normalize,dite_eq_left (wide_known k)]
  unfold Tape.size T Tape.stop leftSize width
  simp only [wide]
  omega

theorem unbounded (M : Networks) (k : ℕ) :
    ∃ a : Input, ∃ d > k, Odd d ∧ Hubs (build M a).val.1 d := by
  let z := Undirected.normalize (wide k)
  have hh : k < Tape.size M z := growing M k
  have ha := (size_bounds M z).1
  have hd := (size_bounds M z).2.2.2
  exact ⟨wide k,f M z+1,by omega,⟨f M z/2,by omega⟩,degrees M z⟩
end SmithOdd.Short.Geometry
