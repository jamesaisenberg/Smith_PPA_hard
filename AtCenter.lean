module

public import FullPassive

@[expose] public section

/-! Locate the addressed visit of a marker. Synchronize the physical bank
with the guard multiset at that precise instant, including reverse visits. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
variable {M : Networks} {z : Known} {v : Setting} {s : Schedule.Bank}
    {H J : State} {W : Wiring} {p : List Job} {A B : Visits.Bank}
    {P : List Action} {L : List Center} {i k : ℕ}

theorem locate (hn : nodes H = ↑(table M z)) (hs : reflects M z H s)
    (hw : Ready (span M z) (domain M z) (address M z) s W)
    (he : Exec H p J) (hp : p.map Prod.snd = P) (ha : active H = A)
    (h : Runs v A P B L) (hh : Visits.target P k = some i) :
    ∃ (r t : List Job) (c : Center) (j : ℕ) (U : State),
      p = r ++ (j,fire c) :: t ∧ k = Visits.length (r.map Prod.snd) + 2 ∧
      c ∈ L ∧ c.target = i ∧ active U = ↑c.guard ∧
      nodes (row (j,c.main) (some c.rev) + U) = ↑(table M z) ∧
      Result M z (span M z) W r (row (j,c.main) (some c.rev) + U) := by
  induction h generalizing H J W s p k with
  | nil => cases hh
  | install _ | remove _ =>
    have h := mem_marks hh
    simp [Visits.marks,enter,leave,Visits.marker] at h
  | center c =>
    obtain ⟨j,rfl⟩ := single_action hp
    obtain ⟨U,rfl,rfl⟩ := he.single rfl
    obtain ⟨hk,hi⟩ : k = 2 ∧ c.target = i := by
      rw [Visits.target] at hh
      by_cases hl : k < cost (fire c)
      · rw [ite_eq_left hl] at hh
        simpa [fire,Visits.marker] using hh
      · rw [ite_eq_right hl] at hh
        cases hh
    ·
      rw [active_add,row_contribution,start,add_comm] at ha
      refine ⟨[],[],c,j,U,rfl,hk,List.mem_cons_self,hi,
        add_right_cancel ha,hn,?_,s,hs,?_⟩
      · rfl
      · exact hw
  | @append A C B P Q L T h g ih₁ ih₂ =>
    obtain ⟨r,t,K,rfl,hr₁,hr₂,h₁,h₂⟩ := split_actions he hp
    rw [target_append] at hh
    split at hh
    · obtain ⟨u,w,c,j,U,rfl,hk,hc,hi,hu,hj,hy⟩ := ih₁ hn hs hw h₁ hr₁ ha hh
      exact ⟨u,w++t,c,j,U,by simp,hk,List.mem_append_left _ hc,hi,hu,hj,hy⟩
    · rename_i hb
      have hres := (execute (realizes M z v) (physical_tests M z v) hn hs hw h₁ hr₁ ha h).1
      obtain ⟨s',hs',hw'⟩ := hres.finish
      have hm : active K = C := sync h₁ (by rw [ha,hr₁]; exact h)
      obtain ⟨u,w,c,j,U,rfl,hk,hc,hi,hu,hj,hy⟩ :=
        ih₂ (h₁.preserve.symm.trans hn) hs' hw' h₂ hr₂ hm hh
      refine ⟨r++u,w,c,j,U,by simp,?_,List.mem_append_right _ hc,hi,hu,hj,hres.append hy⟩
      rw [List.map_append,hr₁,Visits.length,List.map_append,List.sum_append]
      unfold Visits.length at hk hb
      omega

end SmithOdd.Short.Slots

namespace SmithOdd.Short.Geometry
open Undirected Short.Tape Pairing Steps Visits Slots
variable (M : Networks) (z : Known)
def owned (j : Slots.Job) :=
  match j.2 with
  | .route _ _ => True
  | .center _ i _ => i ≠ 0 → j.1 = owner M z i

theorem owned_job (j : Slots.Job) (hj : j ∈ Slots.program M z) : owned M z j := by
  have hx : x M z ≠ y M z := by unfold x y; omega
  have hy : 1 ≠ y M z := by unfold y Tape.T; omega
  have hz : 1 ≠ x M z := by unfold x Tape.T; omega
  have hg (Q : List Net.Gate) (hq : Q ⊆ F M z ++ G M z) (r) (hr : r ∈ Q.flatMap gateJob) :
      owned M z r := by
    obtain ⟨g,hm,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1,h2,h3,_⟩ := gate_separate M z (hq hm)
    simp only [gateJob,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · trivial
    · trivial
    · simp [owned,turn,writer,owner,h1,h2,h3]
  simp only [Slots.program,List.mem_append] at hj
  rcases hj with ((h|h)|h)|h
  · simp only [pFront,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [owned,turn,load,drop,enter,leave,X,Y,owner,hx]
  · exact hg _ (List.subset_append_left _ _) _ h
  · simp only [pSwitch,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((rfl|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|rfl|rfl|rfl <;> trivial
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hback : owned M z (backJob r) ↔ owned M z r := by
      rcases r with ⟨j,a⟩
      cases a <;> rfl
    rw [hback]
    rcases List.mem_cons.mp (List.mem_reverse.mp hr) with rfl|hr
    · simp [owned,turn,C,owner,hy,hz]
    · exact hg _ (List.subset_append_right _ _) _ hr
end SmithOdd.Short.Geometry
