module

public import SmithOdd.LeafStepsPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-! Circuit for the public assignment. The input is the color and
the name. Its outputs fill the second name field, every internal gate,
and the three selector controls. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Payload

variable (M : Books)

def traceBits (z : Known) (s : Name) :=
  let c := s.getD 0 false
  let u := s.drop 1
  let w := leftForm z.val c u
  slot z.val c u ++ (M.left.extend z w ++ extra z w)

def traceWidth (z : Known) := size z.val + M.left.k z + 3
def keyWidth (z : Known) := 1 + size z.val

theorem trace_len (z : Known) (s : Name) (h : s.length = keyWidth z) :
    (traceBits M z s).length = traceWidth M z := by
  have hn : (s.drop 1).length = size z.val := by simp [keyWidth] at h; simp [h]
  have hw : (leftForm z.val (s.getD 0 false) (s.drop 1)).length = leftWidth z.val := by
    simp only [leftForm,leftWidth,List.length_cons,List.length_append,slot_length _ hn]; omega
  simp only [traceBits,List.length_append,slot_length _ hn,(M.left.realizes z).length _ hw,
    extra,traceWidth,List.length_cons,List.length_nil,Nat.add_assoc]

theorem traceBits_poly :
    ComputableInPolyTime (fun p : Known × Name => traceBits M p.1 p.2)
      (encProd encKnown encBits) encBits := by
  have hz := ComputableInPolyTime.fst encKnown encBits
  have ha := val_poly.comp hz
  have hs := ComputableInPolyTime.snd encKnown encBits
  have hc := bitsGetDWithInput hs (.const 0) false
  have hu := bitsDropWithInput hs (.const 1)
  have hw := leftForm_poly ha hc hu
  have hp := A_poly ha hw
  have ht := T_poly ha hw
  have he := M.left.costE.comp (hz.prod hw)
  exact bitsAppend (slot_poly ha hc hu) (bitsAppend he (bitsCons hp (bitsCons ht
    (bitsCons (bool_and.comp (hp.prod ht)) (.const [])))))

structure Trace where
  code : Known → CircuitCode
  poly : ComputableInPolyTime code encKnown Boolean.encCode
  eval : ∀ z s, s.length = keyWidth z → evalCircuitOutputs (code z) s = traceBits M z s

theorem trace_uniform : Nonempty (Trace M) := by
  have hn : ComputableInPolyTime keyWidth encKnown encUnary :=
    (ComputableInPolyTime.const 1).unary_add' field_poly
  have hk : ComputableInPolyTime (traceWidth M) encKnown encUnary :=
    (field_poly.unary_add' M.left.costK).unary_add' (.const 3)
  obtain ⟨c,hc,he⟩ := exists_uniformCircuitCodes hn hk (traceBits_poly M) (trace_len M)
  exact ⟨⟨c,hc,he⟩⟩

variable {M} (C : Trace M) {z : Known}

theorem Trace.fields_eq (l : Left z.val) (hl : l.ok) (u w : Bool) :
    fields (C.code z) ⟨l,u,w⟩ = leftTape M z l ++ [u] := by
  have hp : spelling l = l.color :: leftName l := by cases l <;> rfl
  have hf : prefixField l = l.color :: slot z.val (!l.color) (leftName l) := by
    rw [prefixField,hp]
    cases l.color <;> rfl
  have hn : (spelling l).length = keyWidth z := by
    rw [hp,keyWidth,List.length_cons,left_size hl,Nat.add_comm]
  rw [hp] at hn
  simp only [fields,C.eval _ _ hn,hf,hp,traceBits,leftTape,L,leftForm,
    List.cons_append,List.append_assoc]
  rfl

theorem Trace.word_length {u : Name} (hu : u.length = z.val.1) :
    (word (C.code z) u).length = spanL M z + 1 := by
  have hn : (key u).length = keyWidth z := by simp [key,keyWidth,size,hu]; omega
  rw [word,C.eval _ _ hn,List.length_append,List.length_append,trace_len M _ _ hn,hn]
  simp only [keyWidth,traceWidth,spanL,stop,leftWidth,List.length_cons,List.length_nil]; omega

end SmithOdd.Undirected.Book
