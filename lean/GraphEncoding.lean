import TapeTransport
import SmithOdd.LeafRaw

/-! The released graph can be initialized at *any* proposed name in
polynomial time. No validity test is required by the encoder. -/
namespace SmithOdd.Short.Transport
open Cslib.Complexity Undirected Hub Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- Uniformly write the horizontal and vertical omissions of a move. -/
theorem write_cost {B : α → Board} {m : α → Move} {b : α → ℕ → Bool}
    (h : Sized enc B)
    (hm : ComputableInPolyTime (fun x => ((m x).ring,(m x).slot)) enc encPair)
    (hb : ComputableInPolyTime (fun p : α × ℕ => b p.1 p.2) (encProd enc encNat) encBool) :
    ComputableInPolyTime (fun x => (m x).write (B x) (b x)) enc encCode := by
  have hr := Move.atRing_poly (d := fun p : α × ℕ => m p.1) (hm.fst'.comp (.fst _ _))
    (hm.snd'.comp (.fst _ _)) (.snd _ _)
  have hx := ComputableInPolyTime.fst enc encPair
  have hi := ComputableInPolyTime.snd enc encPair
  have hbit := Move.bits_poly (hr.comp (hx.prod hi.fst')) (hb.comp (hx.prod hi.fst')) hi.snd'
  have hlink : ComputableInPolyTime
      (fun p : α × ℕ => decide ((m p.1).atRing p.2 ≠ 0)) (encProd enc encNat) encBool := by
    fun_prop
  have hlabel : ComputableInPolyTime (fun x => (m x).label (B x)) enc encNat :=
    ite_decide (hm.snd'.decide_eq' (.const 0)) (.const 0) (h.pos .id' hm.fst' hm.snd')
  have he := filterWithInput (test := fun x (p : ℕ × ℕ) => ((m x).marks (b x)).bit p.1 p.2) h.positions hbit
  have hl := filterWithInput (test := fun x => ((m x).marks (b x)).link) h.rings hlink
  have h1 := mapWithInput (f := fun x => (B x).edge) he h.edge
  have h2 := mapWithInput (f := fun x => (B x).link) hl h.link
  exact (hlabel.binary_add' (.const 3)).prod (h1.listAppend' h2)

theorem sized_input {B : Known → Board} (h : Sized encKnown B) :
    Sized (encProd encKnown encBits) (fun q : Known × Name => B q.1) where
  children := h.children.comp (.fst _ _)
  size := h.size.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
  loc := h.loc.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))

variable {C : RawCompiler}

theorem flags_cost (hp : C.Poly) :
    ComputableInPolyTime (fun q : (Known × Name) × ℕ =>
      Payload.flags (C.raw q.1.1).shape.children (Payload.word (C.trace q.1.1) q.1.2) q.2)
      (encProd (encProd encKnown encBits) encNat) encBool := by
  have hx := ComputableInPolyTime.fst encKnown encBits
  have hu := ComputableInPolyTime.snd encKnown encBits
  have hk := bitsCons (.const false) (bitsAppend hu (bitsAppend hu (.const [false,false,false])))
  have hw := bitsAppend hk (bitsAppend (computableInPolyTime_evalCircuitOutputs
    (hp.trace.comp hx) hk) (.const [true]))
  have hz := ComputableInPolyTime.fst (encProd encKnown encBits) encNat
  have hi := idxOfWithInput ((hp.shape.children.comp hx).comp hz)
    (ComputableInPolyTime.snd (encProd encKnown encBits) encNat)
  exact (of_finite (fun b : Bool => !b) (encIn := encBool) (encOut := encBool)).comp
    (listGetDWithInput (bitsToList.comp (hw.comp hz)) hi false)

theorem encode_cost (h : C.Correct) (hp : C.Poly) :
    EncodeCost (RawCompiler.assemble h).compiler := by
  have hq := RawCompiler.efficient h hp
  exact write_cost (B := fun q : Known × Name => (C.raw q.1).B)
    (m := fun q => Payload.exitAt (C.slot q.1))
    (b := fun q => Payload.flags (C.raw q.1).shape.children (Payload.word (C.trace q.1) q.2))
    (sized_input hq.program.board) (hq.program.start.comp (.fst _ _)) (flags_cost hp)

end SmithOdd.Short.Transport
#print axioms SmithOdd.Short.Transport.encode_cost
