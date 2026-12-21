module
public import SmithOdd.HubSequence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform generation of root words and marker positions from a list
of guarded events and polynomial-time access to their local routes. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encJob := encProd encNat encEdgeList
abbrev encJobs := encList encJob
abbrev encRoutes := encProd encEdgeList (encProd encEdgeList (encProd Hub.encPair encEdgeList))
abbrev encKeys := encList encNat
abbrev encEvent := encProd encKeys (encProd encKeys (encProd encNat (encProd encBool encKeys)))
abbrev encEvents := encList encEvent

variable {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool} {T : α → Table}
    {B : α → Address} {s : α → Routes} {b : α → Bool} {i : α → ℕ}
    {q : α → Event} {Q : α → List Event} {W : α → Wiring} {J : α → Jobs} {L : α → Keys}

def TablePoly (enc : α ↪ List Bool) (T : α → Table) :=
  ComputableInPolyTime (fun z : α × ℕ => T z.1 z.2) (encProd enc encNat) encRoutes

def AddressPoly (enc : α ↪ List Bool) (B : α → Address) :=
  ComputableInPolyTime (fun z : α × ℕ => B z.1 z.2) (encProd enc encNat) Hub.encPair

theorem TablePoly.comp {f : β → α} (h : TablePoly enc T) (hf : ComputableInPolyTime f out enc) :
    TablePoly out (fun x => T (f x)) :=
  ComputableInPolyTime.comp h ((hf.comp (.fst _ _)).prod (.snd _ _))

theorem AddressPoly.comp {f : β → α} (h : AddressPoly enc B) (hf : ComputableInPolyTime f out enc) :
    AddressPoly out (fun x => B (f x)) :=
  ComputableInPolyTime.comp h ((hf.comp (.fst _ _)).prod (.snd _ _))

theorem TablePoly.apply (h : TablePoly enc T) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => T x (i x)) enc encRoutes :=
  ComputableInPolyTime.comp h (id'.prod hi)

theorem route_poly (hs : ComputableInPolyTime s enc encRoutes)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => route (s x) (b x)) enc encEdgeList := by
  unfold route right left
  fun_prop

theorem retreat_poly (hs : ComputableInPolyTime s enc encRoutes)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => retreat (s x) (b x)) enc encEdgeList :=
  inverse_poly hs.fst' (route_poly hs hb)

theorem link_poly (hs : ComputableInPolyTime s enc encRoutes)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => link (s x) (b x)) enc Hub.encPair := by
  have ha : ComputableInPolyTime (fun x => side (s x) false) enc encEdgeList :=
    run_poly hs.fst' hs.snd'.fst'
  have hp := partner_poly (ComputableInPolyTime.const 0) ha
  unfold link undo center
  fun_prop

theorem enable_poly (h : TablePoly enc T) (hl : ComputableInPolyTime L enc encKeys) :
    ComputableInPolyTime (fun x => enable (T x) (L x)) enc encJobs :=
  mapWithInput hl ((ComputableInPolyTime.snd enc encNat).prod
    (ComputableInPolyTime.snd' h).snd'.snd')

theorem disable_poly (h : TablePoly enc T) (hl : ComputableInPolyTime L enc encKeys) :
    ComputableInPolyTime (fun x => disable (T x) (L x)) enc encJobs :=
  mapWithInput ((listReverse encNat).comp hl) ((ComputableInPolyTime.snd enc encNat).prod
    (retreat_poly h (.const true)))

theorem prefix_poly (h : TablePoly enc T) (hq : ComputableInPolyTime q enc encEvent) :
    ComputableInPolyTime (fun x => prefixJobs (T x) (q x)) enc encJobs := by
  have hm := hq.snd'.snd'.fst'
  have hc := hm.prod (route_poly (h.apply hm) hq.snd'.snd'.snd'.fst')
  exact (enable_poly h hq.snd'.fst').listAppend' (cons encJob |>.comp (hc.prod (.const [])))
    |>.listAppend' (disable_poly h hq.fst')

theorem suffix_poly (h : TablePoly enc T) (hq : ComputableInPolyTime q enc encEvent) :
    ComputableInPolyTime (fun x => suffixJobs (T x) (q x)) enc encJobs := by
  have hm := hq.snd'.snd'.fst'
  have hb := (ComputableInPolyTime.of_finite (fun b : Bool => !b)
    (encIn := encBool) (encOut := encBool)).comp hq.snd'.snd'.snd'.fst'
  have hc := hm.prod (retreat_poly (h.apply hm) hb)
  exact (enable_poly h hq.snd'.snd'.snd'.snd').listAppend'
    (cons encJob |>.comp (hc.prod (.const []))) |>.listAppend' (disable_poly h hq.snd'.fst')

theorem event_poly (h : TablePoly enc T) (hq : ComputableInPolyTime q enc encEvent) :
    ComputableInPolyTime (fun x => event (T x) (q x)) enc encJobs := by
  have hm := hq.snd'.snd'.fst'
  have hc := link_poly (h.apply hm) hq.snd'.snd'.snd'.fst'
  have hj := hm.prod ((cons Hub.encPair).comp (hc.prod (.const [])))
  exact ((prefix_poly h hq).listAppend' ((cons encJob).comp (hj.prod (.const [])))).listAppend'
    (suffix_poly h hq)

theorem jobs_poly (h : TablePoly enc T) (hq : ComputableInPolyTime Q enc encEvents) :
    ComputableInPolyTime (fun x => programJobs (T x) (Q x)) enc encJobs :=
  flatMapWithInput hq (event_poly (h.comp (.fst _ _)) (.snd _ _))

theorem batch_poly (h : AddressPoly enc B) (hj : ComputableInPolyTime J enc encJobs) :
    ComputableInPolyTime (fun x => batch (B x) (J x)) enc encScript := by
  have hj' := ComputableInPolyTime.snd enc encJob
  have ha := ComputableInPolyTime.comp h ((ComputableInPolyTime.fst enc encJob).prod hj'.fst')
  exact flatMapWithInput hj (visit_poly ha.fst' ha.snd' hj'.snd')

theorem warm_poly (hw : ComputableInPolyTime W enc encEdgeList) (h : AddressPoly enc B)
    (ht : TablePoly enc T) (hl : ComputableInPolyTime L enc encKeys) :
    ComputableInPolyTime (fun x => warm (W x) (B x) (T x) (L x)) enc encEdgeList :=
  run_poly hw (compile_poly hw (batch_poly h (enable_poly ht hl)))

theorem code_poly (hw : ComputableInPolyTime W enc encEdgeList) (h : AddressPoly enc B)
    (ht : TablePoly enc T) (hl : ComputableInPolyTime L enc encKeys)
    (hq : ComputableInPolyTime Q enc encEvents) :
    ComputableInPolyTime (fun x => code (W x) (B x) (T x) (L x) (Q x)) enc encEdgeList :=
  compile_poly (warm_poly hw h ht hl) (batch_poly h (jobs_poly ht hq))

theorem Plan.root_poly {n : α → ℕ} {D : α → ℕ → Prop}
    (p : ∀ x, Plan (n x) (W x) (D x) (T x) (B x) (Q x))
    (hw : ComputableInPolyTime W enc encEdgeList) (h : AddressPoly enc B)
    (ht : TablePoly enc T) (hl : ComputableInPolyTime (fun x => (p x).first) enc encKeys)
    (hq : ComputableInPolyTime Q enc encEvents) :
    Hub.Word.Poly enc (fun x => (p x).root) :=
  Closing.poly (fun x => (p x).closes) (warm_poly hw h ht hl) (code_poly hw h ht hl hq)

theorem marker_poly (h : AddressPoly enc B) (hj : ComputableInPolyTime J enc encJobs) :
    ComputableInPolyTime (fun x => marker (B x) (J x)) enc encNat :=
  ((ComputableInPolyTime.const 2).binary_mul' (unary_to_binary.comp
    ((length_list encOp).comp (batch_poly h hj)))).binary_add' (.const 5)

theorem before_poly (h : TablePoly enc T) (hp : ComputableInPolyTime Q enc encEvents)
    (hq : ComputableInPolyTime q enc encEvent) :
    ComputableInPolyTime (fun x => beforeJobs (T x) (Q x) (q x)) enc encJobs :=
  (jobs_poly h hp).listAppend' (prefix_poly h hq)

def marks (B : Address) (T : Table) (Q : List Event) : List ℕ :=
  (List.range Q.length).map fun i =>
    marker B (beforeJobs T (Q.take i) (Q.getD i ([],[],0,false,[])))

theorem marks_poly (h : AddressPoly enc B) (ht : TablePoly enc T)
    (hq : ComputableInPolyTime Q enc encEvents) :
    ComputableInPolyTime (fun x => marks (B x) (T x) (Q x)) enc encKeys := by
  have hx := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have hv := hq.comp hx
  exact mapWithInput (ComputableInPolyTime.range.comp ((length_list encEvent).comp hq))
    (marker_poly (h.comp hx) (before_poly (ht.comp hx) (listTakeWithInput hv hi)
      (listGetDWithInput hv hi ([],[],0,false,[]))))

end SmithOdd.Pairing.Schedule
