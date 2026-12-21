module

public import ShortTest

@[expose] public section

/-! Global command legality and trace for arbitrary addressed executions
agreeing with the abstract selector semantics. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Function
variable {M : Networks} {z : Known} {v : Setting} {F : Judge} {s : Schedule.Bank}
    {H J U : State} {i : ℕ} {b : Sel} {d : Option Bool} {W : Wiring}
    {n : ℕ} {R : Wiring → Prop} {a : Action} {p : List Job}
    {A B : Visits.Bank} {P : List Action} {L : List Center}

def stateAfter (M : Networks) (z : Known) (W : Wiring) (p : List Job) :=
  (compile W (expand M z p)).foldl step W

def atStep (R : Wiring → Prop) (M : Networks) (z : Known) (W : Wiring) (p : List Job)
    (k : ℕ) := R (stateAt W (compile W (expand M z p)) k)

structure Result (M : Networks) (z : Known) (n : ℕ) (W : Wiring) (p : List Job) (J : State) : Prop where
  legal : legalWord W (compile W (expand M z p)) = true
  finish : ∃ t : Schedule.Bank, reflects M z J t ∧
    Ready n (domain M z) (address M z) t (stateAfter M z W p)

theorem single_result (hn : nodes (row (i,selector a) (src a) + U) = ↑(table M z))
    (hs : reflects M z (row (i,selector a) (src a) + U) s)
    (hw : Ready n (domain M z) (address M z) s W) :
    Result M z n W [(i,a)] (row (i,selector a) (dst a) + U) := by
  have hi : domain M z i :=
    List.mem_map_of_mem (f := Prod.fst) (occupied hn ((i,selector a),src a)
      (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))))
  have h := hw.single hi (placed hs)
  constructor
  · rw [expand,batch,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact h.1
  · refine ⟨_,hs.next hn _,?_⟩
    rw [stateAfter,expand,batch,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    exact h.2

theorem Result.append {q : List Job} {K : State} (h : Result M z n W p J)
    (g : Result M z n (stateAfter M z W p) q K) : Result M z n W (p++q) K := by
  constructor
  · rw [expand_append,compile_append,legal_append,Bool.and_eq_true]
    exact ⟨h.legal,g.legal⟩
  · rw [stateAfter,expand_append,compile_append,List.foldl_append]
    exact g.finish

theorem atStep_append (M : Networks) (z : Known) (R : Wiring → Prop) (W : Wiring)
    (p q : List Job) :
    atStep R M z W (p++q) =
    join (p.map Prod.snd) (atStep R M z W p) (atStep R M z (stateAfter M z W p) q) := by
  funext k
  unfold atStep join
  rw [expand_append,compile_append,←expand_length M z p,←Schedule.compile_length W]
  split
  · rename_i hk; rw [at_left hk.le]
  · rename_i hk; rw [at_right (Nat.le_of_not_gt hk)]; rfl

theorem isolated_action (hr : Realizes n (domain M z) (address M z) F R)
    (ht : tests M z v F) (hn : nodes H = ↑(table M z)) (hs : reflects M z H s)
    (hw : Ready n (domain M z) (address M z) s W)
    (he : Exec H p J) (hp : p.map Prod.snd = [a]) (ha : active H = A) :
    Result M z n W p J ∧ ∃ U, A = prior a + active U ∧ atStep R M z W p = observed v U a := by
  obtain ⟨i,rfl⟩ := single_action hp
  obtain ⟨U,rfl,rfl⟩ := he.single rfl
  refine ⟨single_result hn hs hw,U,?_,?_⟩
  · rw [←ha,active_add,row_contribution]; rfl
  · exact funext (fun k => propext (visit_test hr ht hn hs hw k))

theorem execute (hr : Realizes n (domain M z) (address M z) F R)
    (ht : tests M z v F) (hn : nodes H = ↑(table M z)) (hs : reflects M z H s)
    (hw : Ready n (domain M z) (address M z) s W)
    (he : Exec H p J) (hp : p.map Prod.snd = P) (ha : active H = A) (h : Runs v A P B L) :
    Result M z n W p J ∧ Trace v A P B L (atStep R M z W p) := by
  induction h generalizing H J W s p with
  | nil A =>
    obtain rfl := List.map_eq_nil_iff.mp hp
    obtain rfl := he.empty rfl
    have hh : atStep R M z W [] = (fun _ => ok v A) := by
      funext k; apply propext
      simp only [atStep,expand,batch,List.map_nil,List.flatMap_nil,compile_nil,stateAt,
        List.take_nil,List.foldl_nil]
      rw [hr.rest hw,accepts_iff ht hn hs,ha]
    rw [hh]
    exact ⟨⟨rfl,s,hs,hw⟩,.nil _⟩
  | @append A C B P Q L T h g ih₁ ih₂ =>
    obtain ⟨r,t,K,rfl,hr₁,hr₂,h₁,h₂⟩ := split_actions he hp
    obtain ⟨r₁,t₁⟩ := ih₁ hn hs hw h₁ hr₁ ha
    obtain ⟨s',hs',hw'⟩ := r₁.finish
    have hk : active K = C := sync h₁ (by rw [ha,hr₁]; exact h)
    obtain ⟨r₂,t₂⟩ := ih₂ (h₁.preserve.symm.trans hn) hs' hw' h₂ hr₂ hk
    rw [atStep_append,hr₁]
    exact ⟨r₁.append r₂,t₁.append t₂⟩
  | @install A b h =>
    obtain ⟨h₁,U,hu,heq⟩ := isolated_action hr ht hn hs hw he hp ha
    have hu' : A = active U := by simpa [prior,enter,selector,src,contribution] using hu
    rw [heq]
    rw [hu'] at h ⊢
    exact ⟨h₁,.install h⟩
  | @remove A b h =>
    obtain ⟨h₁,U,hu,heq⟩ := isolated_action hr ht hn hs hw he hp ha
    have hu' : A = active U := by
      rw [add_comm] at hu
      exact add_left_cancel (show ({b} : Visits.Bank) + A = {b} + active U from hu)
    rw [heq]
    rw [hu'] at h ⊢
    exact ⟨h₁,.remove h⟩
  | center c =>
    obtain ⟨h₁,U,hu,heq⟩ := isolated_action hr ht hn hs hw he hp ha
    have hu' : (↑c.guard : Visits.Bank) = active U := by
      rw [start,add_comm] at hu
      exact add_left_cancel hu
    have hh : observed v U (fire c) = crossing v c := by
      funext k; apply propext
      rw [observed,←hu',ok_list]; rfl
    rw [heq,hh]
    exact ⟨h₁,.center c⟩

end SmithOdd.Short.Slots
