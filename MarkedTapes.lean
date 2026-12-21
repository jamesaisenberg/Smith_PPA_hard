module

public import GraphEncoding
public import SharedLayout
public import ShortMain

@[expose] public section

/-! Marked tours, modulo equality of their edge sets, correspond bijectively
to accepted path tapes for any realization. This statement ranges over all
tours, including tours presented in an arbitrary order or direction. -/
namespace SmithOdd.Short
open Cslib.Complexity Undirected Hub Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape
variable {M : Networks} (P : Short.Layout M) (z : Known)

namespace Layout
def readTour (p : List ℕ) := P.phases (z,(P.wires z).decode p)
def tour (w : Name) := (P.wires z).order (P.place (z,w))

theorem tour_spec {w : Name} (hw : PathTape M z w) :
    (state (P.place (z,w))).Realizes (P.wires z).layout (P.tour z w) :=
  ((P.wires z).order_spec ((P.classify z _).mpr ⟨w,(path_tape_iff M z w).mp hw,rfl⟩)).2

theorem tour_classify {p : List ℕ} (hp : (P.wires z).layout.Tour p) :
    PathTape M z (P.readTour z p) ∧
    state ((P.wires z).decode p) = state (P.place (z,P.readTour z p)) := by
  obtain ⟨w,hw,he⟩ := (P.classify z _).mp ((P.wires z).realizes_decode hp).valid
  have h : P.readTour z p = w := P.inverse z _ _ hw he
  rw [h]
  exact ⟨(path_tape_iff M z _).mpr hw,he⟩

theorem read_tour {w : Name} (hw : PathTape M z w) :
    P.readTour z (P.tour z w) = w := by
  have ht := P.tour_spec z hw
  exact P.inverse z _ _ ((path_tape_iff M z _).mp hw)
    ((((P.wires z).realizes_decode ht.1).eq_iff ht).mpr rfl)

theorem tour_read {p : List ℕ} (hp : (P.wires z).layout.Tour p) :
    tourEdges p = tourEdges (P.tour z (P.readTour z p)) := by
  obtain ⟨hw,he⟩ := P.tour_classify z hp
  exact (((P.wires z).realizes_decode hp).eq_iff (P.tour_spec z hw)).mp he

theorem same_tape {p q : List ℕ} (hp : (P.wires z).layout.Tour p)
    (hq : (P.wires z).layout.Tour q) :
    P.readTour z p = P.readTour z q ↔ tourEdges p = tourEdges q := by
  constructor
  · intro he
    exact (P.tour_read z hp).trans (by rw [he,← P.tour_read z hq])
  · intro he
    obtain ⟨hw,hq'⟩ := P.tour_classify z hq
    exact P.inverse z _ _ ((path_tape_iff M z _).mp hw)
      (((((P.wires z).realizes_decode hp).eq_iff
        ((P.wires z).realizes_decode hq)).mpr he).trans hq')

def markedEdges := {E // ∃ p, (P.wires z).layout.Tour p ∧ tourEdges p = E}

noncomputable def bijection :
    {w // PathTape M z w} ≃ P.markedEdges z where
  toFun w := ⟨tourEdges (P.tour z w.1),_,(P.tour_spec z w.2).1,rfl⟩
  invFun e := ⟨P.readTour z e.2.choose,(P.tour_classify z e.2.choose_spec.1).1⟩
  left_inv w := by
    apply Subtype.ext
    let e : P.markedEdges z := ⟨tourEdges (P.tour z w.1),_,(P.tour_spec z w.2).1,rfl⟩
    exact ((P.same_tape z e.2.choose_spec.1 (P.tour_spec z w.2).1).mpr
      e.2.choose_spec.2).trans (P.read_tour z w.2)
  right_inv e := Subtype.ext ((P.tour_read z e.2.choose_spec.1).symm.trans e.2.choose_spec.2)

theorem tour_cost (hp : P.Poly) : ComputableInPolyTime
    (fun q : Known × Name => P.tour q.1 q.2) (encProd encKnown encBits) Double.encTour := by
  have hw : Efficient (encProd encKnown encBits) (fun q : Known × Name => P.wires q.1) :=
    ⟨hp.wires.core.comp (.fst _ _), hp.wires.hub.comp (.fst _ _),
      hp.wires.start.comp (.fst _ _),hp.wires.ports.comp (.fst _ _),
      hp.wires.mate.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)),
      hp.wires.attach.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))⟩
  exact hw.order hp.place

theorem readTour_cost (hp : P.Poly) : ComputableInPolyTime
    (fun q : Known × List ℕ => P.readTour q.1 q.2) (encProd encKnown Double.encTour) encBits :=
  hp.phases.comp ((ComputableInPolyTime.fst _ _).prod hp.wires.decode)
end Layout

end SmithOdd.Short
