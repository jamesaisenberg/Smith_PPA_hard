module
public import SmithOdd.MixedPlan
public import SmithOdd.LeafD6

/-! Track a reserved pair through compilation. It suffices for one
statically specified endpoint of each operation to avoid both ends
of the pair. Legality forces the other contact to be its mate. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open SelectorBlock.Interval (shift)
open Hub.Word (reservedAt)
variable {N i j a b : ℕ} {W S : Wiring} {F : ArraySpec}

def safe (N i : ℕ) := i < Grid.left N + 30 ∨ Grid.left N + 35 < i

def protects (N : ℕ) (op : Op) : Prop :=
  (op.1.1 = false ∧ safe N op.2.1) ∨ (op.1.2 = false ∧ safe N op.2.2)

theorem pair_bounds (h : (a,b) ∈ reservedAt (Grid.left N)) :
    a ≠ 0 ∧ b ≠ 0 ∧ ¬ safe N a ∧ ¬ safe N b := by
  simp [reservedAt,SelectorBlock.Ownership.reserved,rename,shift,safe] at h ⊢
  omega

theorem initial_pair (h : (a,b) ∈ reservedAt (Grid.left N)) : (a,b) ∈ initial N := by
  simp [reservedAt,SelectorBlock.Ownership.reserved,rename,shift] at h
  have aux (k : ℕ) (hk : k < 19) : (Grid.left N + 2*k,Grid.left N + 2*k+1) ∈ initial N := by
    have hh := Grid.present (by unfold count; omega : 1 + 12*N + k < count N)
    unfold initial Grid.left
    convert hh using 1
    congr 1 <;> omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact aux 15 (by decide)
  · exact aux 16 (by decide)
  exact aux 17 (by decide)

theorem survives {L : Schedule.Script} (h : (a,b) ∈ reservedAt (Grid.left N))
    (hw : Sparse W) (ha : (a,b) ∈ W)
    (hv : legalWord W (compile W L) = true) (hp : ∀ u ∈ L, protects N u) :
    (a,b) ∈ (compile W L).foldl step W ∧
    ∀ c ∈ compile W L, c.1 ≠ a ∧ c.1 ≠ b := by
  induction L generalizing W with
  | nil => exact ⟨ha,by simp⟩
  | cons u R ih =>
    rw [compile_cons,legalWord,Bool.and_eq_true] at hv
    obtain ⟨h0,h1,h2,h3⟩ := pair_bounds h
    have hs : safe N (resolve W u).1 ∨ safe N (resolve W u).2 := by
      rcases hp _ List.mem_cons_self with ⟨he,hs⟩|⟨he,hs⟩
      · left; simpa [resolve,he] using hs
      right; simpa [resolve,he] using hs
    have hc : (resolve W u).1 ≠ a ∧ (resolve W u).1 ≠ b := by
      have he := hv.1
      simp only [legal,Bool.and_eq_true,beq_iff_eq] at he
      have hab : partner a W = b := partner_of_mem hw.nodup (.inl ha)
      have hba : partner b W = a := partner_of_mem hw.nodup (.inr ha)
      grind
    have hk : (a,b) ∈ step W (resolve W u) := by
      simp [step,removeAt,ha,hc.1,hc.2,h0.symm,h1.symm]
    obtain ⟨hfin,hall⟩ := ih (hw.next hv.1) hk hv.2 (fun t ht => hp _ (List.mem_cons_of_mem _ ht))
    rw [compile_cons,List.foldl_cons]
    exact ⟨hfin,fun c he => (List.mem_cons.mp he).elim (fun e => e.symm ▸ hc) (hall c)⟩

theorem local_bound {c : Wire} (hw : Sparse W) (hl : legalWord W S = true) (hc : c ∈ S) :
    c.2 ∈ ends W := by
  induction S generalizing W with
  | nil => contradiction
  | cons d S ih =>
    rw [legalWord,Bool.and_eq_true] at hl
    rcases List.mem_cons.mp hc with rfl|h
    · exact (legal_mem hl.1).2
    exact (hw.step_perm hl.1).mem_iff.mp (ih (hw.next hl.1) hl.2 h)

def limited (N : ℕ) (L : Wiring) := ∀ c ∈ L, safe N c.2

theorem undo_limited (W : Wiring) (h : limited N S) : limited N (inverse W S) := by
  induction S generalizing W with
  | nil => exact h
  | cons c S ih =>
    intro d hd
    rw [inverse,List.mem_append,List.mem_singleton] at hd
    rcases hd with hd|rfl
    · exact ih _ (fun u hu => h _ (List.mem_cons_of_mem _ hu)) _ hd
    exact h c List.mem_cons_self

theorem selector_limited (N : ℕ) (F : ArraySpec) (u : Bool) :
    limited N (route (routes N F N) u) ∧ safe N (link (routes N F N) u).2 := by
  rw [last,SelectorBlock.Interval.path]
  have hh : ∀ b : Bool, (route SelectorBlock.routes b).all (fun c => decide (c.2 < 30)) = true := by
    decide +kernel
  constructor
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have := of_decide_eq_true (List.all_eq_true.mp (hh u) d hd)
    change safe N (shift (Grid.left N) d.2)
    unfold safe shift; split <;> omega
  cases u <;> exact Or.inl (show Grid.left N + 5 < Grid.left N + 30 by omega)

def restricted (N : ℕ) (J : Jobs) := ∀ j ∈ J, j.1 = N → limited N j.2

theorem enable_restricted (N : ℕ) (F : ArraySpec) (K : Keys) :
    restricted N (enable (routes N F) K) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  change i = N → _
  rintro rfl
  exact (selector_limited _ _ true).1

theorem disable_restricted (N : ℕ) (F : ArraySpec) (K : Keys) :
    restricted N (disable (routes N F) K) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  change i = N → _
  rintro rfl
  exact undo_limited _ (selector_limited _ _ true).1

theorem restricted.append {J K : Jobs} (h : restricted N J) (k : restricted N K) :
    restricted N (J ++ K) :=
  fun j hj => (List.mem_append.mp hj).elim (h j) (k j)

theorem program_restricted (N : ℕ) (F : ArraySpec) (Q : List Schedule.Event) :
    restricted N (programJobs (routes N F) Q) := by
  intro j hj
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hj
  suffices restricted N (event (routes N F) q) from this j hq
  unfold event prefixJobs suffixJobs
  refine ((((enable_restricted N F _).append ?_).append (disable_restricted N F _)).append ?_).append
    (((enable_restricted N F _).append ?_).append (disable_restricted N F _))
  all_goals
    intro t ht
    rw [List.mem_singleton] at ht
    subst t
    intro h
    change main q = N at h
  · simpa only [h] using (selector_limited N F (rev q)).1
  · simp only [distinguished,h,limited,List.mem_singleton,forall_eq]
    exact (selector_limited N F (rev q)).2
  · simp only [h,retreat]
    exact undo_limited _ (selector_limited N F (!rev q)).1

theorem call_protected {j : Job} (hi : domain N j.1) (h : limited N j.2) :
    ∀ u ∈ call (address N) j, protects N u := by
  have ha : safe N (address N j.1).1 := by
    unfold domain at hi
    simp only [safe,address,Grid.address,Grid.left]; split <;> simp only <;> omega
  have he : safe N (address N j.1).2 := by
    unfold domain at hi
    simp only [safe,address,Grid.address,Grid.left]; split <;> simp only <;> omega
  intro u hu
  simp only [call,visit,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|hu|rfl|rfl
  · exact .inl ⟨rfl,he⟩
  · exact .inr ⟨rfl,ha⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    exact .inr ⟨rfl,h _ hc⟩
  · exact .inl ⟨rfl,he⟩
  exact .inl ⟨rfl,.inl (by change 1 < Grid.left N + 30; omega)⟩

theorem protected_batch {J : Jobs} {s t : Bank}
    (hv : Schedule.Valid (domain N) s J t)
    (hw : Ready (width N) (domain N) (address N) s W) (hr : restricted N J) :
    ∀ op ∈ batch (address N) J, protects N op := by
  induction hv generalizing W with
  | nil => simp [batch]
  | @cons s t u j J hd hl _ ih =>
    intro op ho
    rcases List.mem_append.mp (show op ∈ call (address N) j ++ batch (address N) J from ho)
      with h|h
    · refine call_protected hd ?_ _ h
      by_cases he : j.1 = N
      · exact hr _ List.mem_cons_self he
      intro c hc
      have ht := hw.region _ hd
      have hm := (ht.span _).mp (local_bound ht.sparse hl.legal hc)
      simp only [address,ite_eq_right he,Grid.address,Grid.left] at hm
      unfold domain at hd
      unfold safe Grid.left; omega
    exact ih (hw.single hd hl).2 (fun _ h => hr _ (List.mem_cons_of_mem _ h)) _ h

theorem held {Q : List Schedule.Event}
    (p : Plan (width N) (initial N) (domain N) (routes N F) (address N) Q) :
    p.root.Reserved (reservedAt (Grid.left N)) := by
  have hc := (p.prepared.flip (s := rest (routes N F)) (fun _ _ => rfl)).1
  have hot {a b : ℕ} (he : (a,b) ∈ reservedAt (Grid.left N)) :
      (a,b) ∈ warm (initial N) (address N) (routes N F) p.first :=
    (survives he ⟨p.initial.cover.nodup,p.initial.cover.mem.mpr (by unfold width count; omega)⟩
      (initial_pair he) (hc.run p.initial).1
      (protected_batch hc p.initial (enable_restricted N F _))).1
  refine ⟨fun ⟨a,b⟩ h => hot h,?_,?_⟩
  · intro hz
    obtain ⟨⟨a,b⟩,he,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨ha,hb,_⟩ := pair_bounds he
    simp [ha.symm,hb.symm] at hz
  intro c hc' hm
  obtain ⟨⟨a,b⟩,he,hk⟩ := List.mem_flatMap.mp hm
  have hfull : c ∈ code (initial N) (address N) (routes N F) p.first Q := by
    rw [parts p.closes.long]
    exact List.mem_append_left [rear _] hc'
  have hs := (survives he ⟨p.start.cover.nodup,p.start.cover.mem.mpr (by unfold width count; omega)⟩
    (hot he) p.closes.legal (protected_batch p.coherent.valid p.start (program_restricted N F Q))).2 c hfull
  simp [hs.1,hs.2] at hk

end SmithOdd.Undirected.MixedGrid
