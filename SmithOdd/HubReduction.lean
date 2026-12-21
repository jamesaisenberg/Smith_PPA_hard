module

public import SmithOdd.HubPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-! A search reduction on the hub design itself. The search problem asks
for a distinct connected matching state, with equality defined semantically. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM

theorem Wiring.has_code (W : Wiring) {s : State} (hs : s.Valid W.layout) :
    ∃ d, state d = s := by
  obtain ⟨p,hp⟩ := State.valid_iff.mp hs
  exact ⟨W.decode p,((W.realizes_decode hp.1).eq_iff hp).mpr rfl⟩

/-- Inputs can be arbitrary encoded source instances. -/
structure Family (α : Type) where
  wires : α → Wiring
  initial : α → Code
  valid : ∀ x, (state (initial x)).Valid (wires x).layout

namespace Family

variable {α : Type} (F : Family α)

def New (x : α) (r : State) : Prop :=
  r.Valid (F.wires x).layout ∧ r ≠ state (F.initial x)

def Change (x : α) (w : List Bool) : Prop :=
  ∃ d, F.New x (state d) ∧ w = encCode d

def input (x : α) : Double.Input := (F.wires x).input (F.initial x) (F.valid x)

theorem complete (x : α) {r : State} (hr : F.New x r) :
    ∃ q, IsTour (F.input x).M.graph q ∧ (F.input x).M.mark ∈ tourEdges q ∧
      tourEdges q ≠ tourEdges (F.input x).p := by
  obtain ⟨q,hq⟩ := State.valid_iff.mp hr.1
  exact ⟨q,hq.1.valid,hq.1.mark,fun he => hr.2
    ((hq.eq_iff ((F.wires x).order_spec (F.valid x)).2).mpr he)⟩

theorem sound (x : α) {q : List ℕ} (hq : IsTour (F.input x).M.graph q)
    (hm : (F.input x).M.mark ∈ tourEdges q) (hne : tourEdges q ≠ tourEdges (F.input x).p) :
    F.New x (state ((F.wires x).decode q)) := by
  have hr := (F.wires x).realizes_decode (p := q) ⟨hq,hm⟩
  exact ⟨hr.valid,fun he => hne ((hr.eq_iff ((F.wires x).order_spec (F.valid x)).2).mp he)⟩

theorem new_iff (x : α) : (∃ r, F.New x r) ↔ x ∈ searchDomain F.Change := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨d,rfl⟩ := (F.wires x).has_code hr.1
    exact mem_searchDomain.mpr ⟨encCode d,d,hr,rfl⟩
  · rintro hx
    obtain ⟨_,d,hd,_⟩ := mem_searchDomain.mp hx
    exact ⟨_,hd⟩

variable {enc : α ↪ List Bool}

structure Poly (enc : α ↪ List Bool) (F : Family α) : Prop where
  wires : Efficient enc F.wires
  initial : ComputableInPolyTime F.initial enc encCode

theorem to_marked (hf : F.Poly enc) :
    SearchReducible enc Double.encInput F.Change Double.MarkedSmith := by
  let D : Decoder Double.encTour := Decoder.list Decoder.nat
  refine ⟨F.input,fun z => encCode ((F.wires z.1).decode (D.decode z.2)),
    hf.wires.input hf.initial F.valid,?_,?_,?_⟩
  · exact (hf.wires.decode.comp ((ComputableInPolyTime.fst enc encBits).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd enc encBits)))).of_enc_eq fun _ => rfl
  · intro x hx
    obtain ⟨r,hr⟩ := (F.new_iff x).mpr hx
    obtain ⟨q,hq,hm,hn⟩ := F.complete x hr
    exact mem_searchDomain.mpr ⟨Double.encTour q,q,hq,hm,hn,rfl⟩
  · rintro x _ ⟨q,hq,hm,hn,rfl⟩
    change F.Change x (encCode ((F.wires x).decode (D.decode (Double.encTour q))))
    rw [D.decode_enc]
    exact ⟨_, F.sound x hq hm hn, rfl⟩

theorem reduction (hf : F.Poly enc) :
    SearchReducible enc encSMITH F.Change SMITH_odd :=
  (F.to_marked hf).trans Double.reduction

end Family
end SmithOdd.Hub
