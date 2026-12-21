module

public import SmithOdd.HubReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

@[expose] public section

/-! Extracted from SmithOdd/TwoHubs.lean at 3760210dac31da73c08c032327bc171448562a6c.
Only the output promise and the generic doubling lemma are needed here.
This version avoids importing the earlier graph reduction. -/
namespace SmithOdd.TwoHubs
open Cslib.Complexity Turing.MultiTapeTM

def Shape (G : Graph) : Prop :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = G.induced.degree v ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3

abbrev Restricted := {x : Instance // Shape x.val.1}

def enc : Restricted ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)

def Problem (x : Restricted) (w : List Bool) : Prop := SMITH_odd x.val w

theorem shape (L : Hub.Layout) : Shape L.M.doubled := by
  let M := L.M
  have hu := M.hu
  refine ⟨⟨Double.tag false M.u,(M.tag_mem false _).mpr hu⟩,
    ⟨Double.tag true M.u,(M.tag_mem true _).mpr hu⟩,?_,?_,?_⟩
  · exact (M.cross_adj false M.u M.u).mpr ⟨rfl,Or.inl rfl⟩
  · exact (M.degree_tag hu false).trans (M.degree_tag hu true).symm
  · rintro ⟨x,hx⟩ h₀ h₁
    obtain ⟨i,y,rfl⟩ := Double.tag_cases x
    have hy := (M.tag_mem i y).mp hx
    have ne : y ≠ M.u := by
      rintro rfl
      cases i
      · exact h₀ rfl
      · exact h₁ rfl
    refine (M.degree_tag hy i).trans ?_
    rw [← Hub.neighborhood_degree M.graph hy]
    rcases L.vertices _ hy with h|hp|hc
    · exact (ne h).elim
    · exact L.port_degree hp
    · exact L.core_degree _ hc

/-- Keep the concrete builder from hub expansion and doubling, so its
output proof can include the degree bound. The decoder accepts any tour. -/
theorem family {α : Type} (F : Hub.Family α) {e : α ↪ List Bool}
    (hf : F.Poly e) : SearchReducible e enc F.Change Problem := by
  let D : Decoder Double.encTour := Decoder.list Decoder.nat
  let f := fun x => F.input x
  let g := fun z : α × List Bool => Double.decode (f z.1,z.2)
  have fp : ComputableInPolyTime f e Double.encInput :=
    hf.wires.input hf.initial F.valid
  have gp : ComputableInPolyTime g (encProd e encBits) encBits :=
    Double.decode_poly.comp ((fp.comp (ComputableInPolyTime.fst e encBits)).prod
      (ComputableInPolyTime.snd e encBits))
  refine ⟨fun x => ⟨Double.build (f x),shape (F.wires x).layout⟩,
    fun z => Hub.encCode ((F.wires z.1).decode (D.decode (g z))),
    (Double.build_poly.comp fp).of_enc_eq (fun _ => rfl),
    (hf.wires.decode.comp ((ComputableInPolyTime.fst e encBits).prod
      (D.computableInPolyTime.comp gp))).of_enc_eq (fun _ => rfl),?_,?_⟩
  · intro x hx
    obtain ⟨r,hr⟩ := (F.new_iff x).mpr hx
    exact mem_searchDomain.mpr (((f x).M.doubled_iff (f x).odd (f x).route).mpr
      (F.complete x hr))
  · intro x w hw
    let q := Double.Marked.recover (f x).p
      (Graph.decodeVertexList (f x).M.doubled.vertices w)
    obtain ⟨ht,hm,hn⟩ := (f x).M.certificate_ok (f x).odd (f x).route hw
    change F.Change x (Hub.encCode ((F.wires x).decode (D.decode (Double.encTour q))))
    rw [D.decode_enc]
    exact ⟨_,F.sound x ht hm hn,rfl⟩

end SmithOdd.TwoHubs
