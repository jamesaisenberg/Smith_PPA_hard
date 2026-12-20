module
public import SmithOdd.Connectivity

/-! On an even ring, every odd exit detects a connectivity change in
the surrounding network. All vertices outside the ring are retained. -/
@[expose] public section
namespace SmithOdd.Ring
open Network

/-- Canonical orientation of the wires common to neighboring rows. -/
def common (n j u v : ℕ) := u < v ∧ v < n ∧ shared n j u v
def spare (n j u : ℕ) :=
  u ≠ 0 ∧ u ≠ j ∧ u ≠ oldMate n j ∧ u ≠ newMate n j

section
variable {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n)

include hn he hj hl
private theorem common_formula (u v : ℕ) :
    common n j u v ↔
      (1 < j ∧ j < n-1 ∧ u = 1 ∧ v = n-1) ∨
      (v = u+1 ∧ v < n ∧
        ((u%2 = 0 ∧ 2 ≤ u ∧ v < j) ∨ (u%2 = 1 ∧ j < u))) := by
  unfold common shared
  rw [intact_iff n j u v hj]
  grind

theorem common_spare {u v : ℕ} (h : common n j u v) : spare n j u ∧ spare n j v := by
  rw [common_formula hn he hj hl] at h
  unfold spare oldMate newMate
  grind

theorem common_disjoint {u v a b : ℕ} (h : common n j u v) (k : common n j a b)
    (ov : u = a ∨ u = b ∨ v = a ∨ v = b) : u = a ∧ v = b := by
  rw [common_formula hn he hj hl] at h k
  grind

theorem common_exists {u : ℕ} (hu : u < n) (hs : spare n j u) :
    ∃ a b, common n j a b ∧ (u = a ∨ u = b) := by
  unfold spare oldMate newMate at hs
  by_cases h1 : u = 1 ∨ u = n-1
  · refine ⟨1,n-1, (common_formula hn he hj hl _ _).mpr ?_, by grind⟩
    grind
  by_cases h2 : (u < j ∧ u%2 = 0) ∨ (j < u ∧ u%2 = 1)
  · refine ⟨u,u+1,(common_formula hn he hj hl _ _).mpr ?_, Or.inl rfl⟩
    grind
  · refine ⟨u-1,u,(common_formula hn he hj hl _ _).mpr ?_, Or.inr rfl⟩
    grind
end
end SmithOdd.Ring

namespace SmithOdd.Ring
open Network

open scoped Classical in
noncomputable def commonList (n j : ℕ) : Wires ℕ :=
  (Finset.range n ×ˢ Finset.range n).toList.filter
    (fun e => decide (common n j e.1 e.2))

theorem mem_common {n j u v : ℕ} : (u,v) ∈ commonList n j ↔ common n j u v := by
  simp only [commonList, List.mem_filter, Finset.mem_toList, Finset.mem_product,
    Finset.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨lt_trans h.1 h.2.1,h.2.1⟩,h⟩⟩

section
variable {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n)

include hn he hj hl

private theorem ends_common_nodup : (ends (commonList n j)).Nodup := by
  have nd : (commonList n j).Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  apply List.nodup_flatMap.mpr
  constructor
  · rintro ⟨u,v⟩ h
    have hne := (mem_common.mp h).1.ne
    simpa using hne
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
    rintro ⟨u,v⟩ ⟨a,b⟩ hu ha hne
    apply List.disjoint_left.mpr
    intro z hz hz'
    apply hne
    apply Prod.ext
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
      have hc := common_disjoint hn he hj hl (mem_common.mp hu) (mem_common.mp ha)
        (by grind)
      exact (by simp [hc.1,hc.2])

private theorem mem_ends_common (u : ℕ) :
    u ∈ ends (commonList n j) ↔ u < n ∧ spare n j u := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,hu⟩ := List.mem_flatMap.mp h
    have hc := mem_common.mp hm
    have hs := common_spare hn he hj hl hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact ⟨lt_trans hc.1 hc.2.1,hs.1⟩
    · exact ⟨hc.2.1,hs.2⟩
  · rintro ⟨hu,hs⟩
    obtain ⟨a,b,hc,hx⟩ := common_exists hn he hj hl hu hs
    exact List.mem_flatMap.mpr ⟨(a,b),mem_common.mpr hc,by simpa using hx⟩

theorem common_partition :
    (ends (commonList n j) ++ [0,oldMate n j,newMate n j,j]).Perm (List.range n) := by
  have pos : 0 < j := by omega
  have h4 := four_distinct hn pos hl
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro u
    simp only [List.mem_append, mem_ends_common hn he hj hl, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, spare]
    grind
  · apply List.nodup_append.mpr
    refine ⟨ends_common_nodup hn he hj hl, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil]
      grind
    · intro a ha b hb
      have h := ((mem_ends_common hn he hj hl _).mp ha).2
      unfold spare at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      grind
end
end SmithOdd.Ring

namespace SmithOdd.Ring
open Network
variable {V : Type}

/-- A context contributes one incidence at each ring position and two at
every vertex external to the ring. Equivalently, adding the ring legs to the
exterior incidence word yields two copies of the vertex set. -/
def Context [Fintype V] (n : ℕ) (loc : ℕ → V) (E : Wires V) : Prop :=
  let vs := (Finset.univ : Finset V).toList
  (ends E ++ (List.range n).map loc).Perm (vs ++ vs)

def Uniform (n : ℕ) (loc : ℕ → V) (r : HasWire) (f : Color V) : Prop :=
  ∀ u v, u < v → v < n → r u v → f (loc u) = f (loc v)

def Pass (n : ℕ) (loc : ℕ → V) (E : Wires V) (r : HasWire) : Prop :=
  ∀ f, Respects E f → Uniform n loc r f → Constant f

noncomputable def rest (n j : ℕ) (loc : ℕ → V) (E : Wires V) :=
  E ++ (commonList n j).map (fun e => (loc e.1, loc e.2))

theorem rest_iff {n j : ℕ} {loc : ℕ → V} {E : Wires V} {f : Color V} :
    Respects (rest n j loc E) f ↔ Respects E f ∧ Uniform n loc (shared n j) f := by
  rw [rest, respects_append]
  apply and_congr_right
  intro _
  constructor
  · intro h u v huv hv hw
    exact h _ (List.mem_map_of_mem (mem_common.mpr ⟨huv,hv,hw⟩))
  · intro h e he
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp he
    obtain ⟨h1,h2,h3⟩ := mem_common.mp hm
    exact h u v h1 h2 h3

theorem rest_four [Fintype V] {n j : ℕ} {loc : ℕ → V} {E : Wires V}
    (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n) (h : Context n loc E) :
    OpenFour (rest n j loc E) (loc 0) (loc (oldMate n j)) (loc (newMate n j)) (loc j) := by
  have hpart := (common_partition hn he hj hl).map loc
  simp only [List.map_append,List.map_cons,List.map_nil] at hpart
  apply List.Perm.trans _ h
  simp only [ends,rest,List.flatMap_append,List.flatMap_map,List.append_assoc]
  apply List.Perm.append_left
  simpa only [ends,List.map_flatMap,List.map_cons,List.map_nil] using hpart

private theorem paired_iff {n j x y z : ℕ} (loc : ℕ → V) (E : Wires V)
    (r : HasWire) (hx : 0 < x) (hx' : x < n) (hy : y < n) (hz : z < n)
    (hyz : y ≠ z)
    (h : ∀ u v, u < v → (r u v ↔ shared n j u v ∨
      (u = 0 ∧ v = x) ∨ joins y z u v)) :
    Pass n loc E r ↔ Joined ((loc 0,loc x)::(loc z,loc y)::rest n j loc E) := by
  simp only [Pass, Joined, respects_cons, rest_iff]
  constructor
  · rintro hp f ⟨hf,hg,he,hs⟩
    apply hp f he
    intro u v huv hv hw
    rcases (h u v huv).mp hw with hu|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs u v huv hv hu
    · exact hf
    · exact hg.symm
    · exact hg
  · intro hp f he hr
    refine hp f ⟨hr 0 x hx hx' ((h _ _ hx).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))), ?_,he,?_⟩
    · rcases lt_or_gt_of_ne hyz with hlt|hlt
      · exact (hr _ _ hlt hz ((h _ _ hlt).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩))))).symm
      · exact hr _ _ hlt hy ((h _ _ hlt).mpr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
    · exact fun u v huv hv hw => hr u v huv hv ((h _ _ huv).mpr (.inl hw))

/-- Global XOR for a ring in an arbitrary exterior. It includes both
adjacent-gap cases and requires no promises about exterior connectivity. -/
theorem exit_xor [Fintype V] {n j : ℕ} {loc : ℕ → V} {E : Wires V}
    (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n) (h : Context n loc E) :
    Pass n loc E (exitRow n j) ↔
      ¬ (Pass n loc E (row n (j-1)) ↔ Pass n loc E (row n (j+1))) := by
  have pos : 0 < j := by omega
  obtain ⟨hx,hy,hxj,hyj,hxy,hxn,hyn⟩ := four_distinct hn pos hl
  rw [paired_iff loc E _ hx hxn hl hyn hyj.symm (before hn he hj hl),
      paired_iff loc E _ hy hyn hl hxn hxj.symm (after hn he hj hl),
      paired_iff (j := j) loc E _ pos hl hyn hxn hxy.symm (fun u v huv => by
        rw [third hn pos hl u v huv]
        simp only [joins,or_comm (a := u = oldMate n j ∧ v = newMate n j)])]
  exact global_xor (rest_four hn he hj hl h)

end SmithOdd.Ring
