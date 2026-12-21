module

public import ShortAddresses

@[expose] public section

/-! Extraction of the exact input and output occupancy of an arbitrary
individual visit, including a frame of all untouched blocks. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits

def src : Action → Option Bool
  | .route b d => if d then none else some b.2
  | .center _ _ d => some d
def dst : Action → Option Bool
  | .route b d => if d then some b.2 else none
  | .center _ _ d => some (!d)

variable {H J K : State} {p : List Job} {j : Job}

theorem Exec.empty (h : Exec H p J) (he : p = []) : H = J := by
  induction h with
  | nil => rfl
  | append _ _ ih₁ ih₂ =>
    obtain ⟨hp,hq⟩ := List.append_eq_nil_iff.mp he
    exact (ih₁ hp).trans (ih₂ hq)
  | frame _ _ ih => rw [ih he]
  | _ => cases he

theorem Exec.single (h : Exec H p J) (he : p = [j]) :
    ∃ U : State, H = row (j.1,selector j.2) (src j.2) + U ∧
      J = row (j.1,selector j.2) (dst j.2) + U := by
  induction h with
  | nil => cases he
  | @append H J K p q h g ih₁ ih₂ =>
    cases p with
    | nil =>
      rw [h.empty rfl]
      exact ih₂ he
    | cons a p =>
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      obtain ⟨hp,hq⟩ := List.append_eq_nil_iff.mp he'
      rw [←g.empty hq]
      exact ih₁ (by rw [hp])
  | frame h U ih =>
    obtain ⟨R,ha,hb⟩ := ih he
    exact ⟨R+U,by rw [ha,Multiset.add_assoc],by rw [hb,Multiset.add_assoc]⟩
  | load n d | drop n d | turn n _ d =>
    obtain rfl := (List.cons.inj he).1
    exact ⟨0,by rw [Multiset.add_zero]; rfl,by rw [Multiset.add_zero]; rfl⟩

theorem split_actions {P Q : List Action} (h : Exec H p J)
    (he : p.map Prod.snd = P ++ Q) :
    ∃ r t K, p = r ++ t ∧ r.map Prod.snd = P ∧ t.map Prod.snd = Q ∧
      Exec H r K ∧ Exec K t J := by
  obtain ⟨K,h₁,h₂⟩ := h.split P.length
  exact ⟨_,_,K,(List.take_append_drop _ _).symm,by rw [List.map_take,he,List.take_left],
    by rw [List.map_drop,he,List.drop_left],h₁,h₂⟩

theorem single_action {P : List Job} {a : Action} (he : P.map Prod.snd = [a]) :
    ∃ i, P = [(i,a)] := by
  cases P with
  | nil => cases he
  | cons j R =>
    obtain ⟨i,b⟩ := j
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at he
    exact ⟨i,by rw [he.1,he.2]⟩

def localState : Option Bool → Wiring
  | none => Fast.start
  | some b => side Fast.routes b

theorem local_matches (s : Option Bool) : Matches 26 (localState s) := by
  cases s with
  | none => exact Fast.initial_matches
  | some d => exact run_matches Fast.initial_matches (Fast.good.paths d)

theorem word_ok (a : Action) :
    legalWord (localState (src a)) (localWord a) = true ∧
    SameMates ((localWord a).foldl step (localState (src a))) (localState (dst a)) := by
  cases a with
  | route b d =>
    cases d
    · exact Fast.good.retreat b.2
    · exact ⟨Fast.good.paths b.2,.refl _⟩
  | center b i d => exact Fast.good.transition d

end SmithOdd.Short.Slots
