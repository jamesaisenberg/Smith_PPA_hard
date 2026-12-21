module
public import SmithOdd.Incidence
public import SmithOdd.FiniteWord

/-! A simultaneous choice of rows gives a disjoint union of circuits.
Each passive or active row can be represented by a list with one incidence
per slot. This makes the single-ring XOR applicable at every ring. -/
@[expose] public section
namespace SmithOdd.Ring
open Network Tape

def Represents (n : ℕ) (r : HasWire) :=
  ∃ E : Wires ℕ, (ends E).Perm (List.range n) ∧
    ∀ f : Color ℕ, Respects E f ↔ Uniform n id r f

section
variable {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n)
include hn he hj hl

private theorem represent_aux (x y z : ℕ) (hx : 0 < x) (hx' : x < n)
    (hy : y < n) (hz : z < n) (hyz : y ≠ z)
    (hp : [0,x,y,z].Perm [0,oldMate n j,newMate n j,j]) (r : HasWire)
    (hr : ∀ u v, u < v → (r u v ↔ shared n j u v ∨ (u = 0 ∧ v = x) ∨ joins y z u v)) :
    Represents n r := by
  refine ⟨(0,x)::(y,z)::commonList n j,?_,?_⟩
  · apply List.Perm.trans _ (common_partition hn he hj hl)
    exact (hp.append_right _).trans List.perm_append_comm
  · intro f
    have hc : Respects (commonList n j) f ↔ Uniform n id (shared n j) f := by
      constructor
      · exact fun h u v huv hv hsh => h (u,v) (mem_common.mpr ⟨huv,hv,hsh⟩)
      · rintro h ⟨u,v⟩ hm
        obtain ⟨h1,h2,h3⟩ := mem_common.mp hm
        exact h u v h1 h2 h3
    rw [respects_cons,respects_cons,hc]
    constructor
    · rintro ⟨h1,h2,h3⟩ u v huv hv hw
      rcases (hr u v huv).mp hw with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h3 u v huv hv h
      · exact h1
      · exact h2
      · exact h2.symm
    · intro h
      refine ⟨h _ _ hx hx' ((hr _ _ hx).mpr (.inr (.inl ⟨rfl,rfl⟩))),?_,
        fun u v huv hv hw => h u v huv hv ((hr u v huv).mpr (.inl hw))⟩
      rcases lt_or_gt_of_ne hyz with hlt|hlt
      · exact h _ _ hlt hz ((hr _ _ hlt).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
      · exact (h _ _ hlt hy ((hr _ _ hlt).mpr (.inr (.inr (.inr ⟨rfl,rfl⟩))))).symm

theorem reps_three : Represents n (row n (j-1)) ∧ Represents n (row n (j+1)) ∧
    Represents n (exitRow n j) := by
  have pos : 0 < j := by omega
  obtain ⟨hx,hy,hxj,hyj,hxy,hxn,hyn⟩ := four_distinct hn pos hl
  refine ⟨represent_aux hn he hj hl _ _ _ hx hxn hl hyn hyj.symm ?_ _ (before hn he hj hl),
    represent_aux hn he hj hl _ _ _ hy hyn hl hxn hxj.symm ?_ _ (after hn he hj hl),
    represent_aux hn he hj hl _ _ _ pos hl hxn hyn hxy ?_ _ (third hn pos hl)⟩
  · exact .cons _ (.cons _ (.swap _ _ _))
  · exact .cons _ ((List.perm_append_comm (l₁ := [_,_]) (l₂ := [_])))
  · exact .cons _ (List.perm_append_comm (l₁ := [_]) (l₂ := [_,_]))
end

theorem represents_mode {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0)
    (hj : j = 0 ∨ j%2 = 1) (hl : j < n) (b : Bool) :
    Represents n (Hub.Mode.rowAt n j b) := by
  unfold Hub.Mode.rowAt
  split
  · cases b
    · simpa [show n-1+1 = n by omega] using
        (reps_three hn he (by omega : (n-1)%2 = 1) (by omega)).2.1
    · exact (reps_three hn he (by decide : 1%2 = 1) (by omega)).1
  · exact (reps_three hn he (by tauto : j%2 = 1) hl).2.2

end SmithOdd.Ring
namespace SmithOdd.Hub.Raw
open Network Pairing SmithOdd.Ring Tape

variable (R : Raw)

/-- Fix all rows except the ring whose exit is to be evaluated. -/
def Env (d : Move) (b : ℕ → Bool) (i : ℕ) (r : HasWire) : Prop :=
  ∀ f : Color ℕ, Respects R.fixed f →
    (∀ t ∈ R.B.rings, t ≠ i → Uniform (R.B.size t) (R.B.pos t)
      (Mode.rowAt (R.B.size t) (d.atRing t) (b t)) f) →
    Uniform (R.B.size i) (R.B.pos i) r f → Within R.contacts f (f 0)

theorem accept_env {d : Move} (hd : d.Valid R.B) (b : ℕ → Bool) :
    R.Accept d b ↔ R.Env d b d.ring (Mode.rowAt (R.B.size d.ring) d.slot (b d.ring)) := by
  have he : d.atRing d.ring = d.slot := by simp [Move.atRing]
  constructor
  · intro h f hw hr hi x hx
    obtain ⟨hw,hl⟩ := R.fixed_iff.mp hw
    have hall : R.Rows d b f := by
      refine ⟨?_,hl⟩
      intro t ht
      by_cases eq : t = d.ring
      · subst t; rwa [he]
      · exact hr t ht eq
    exact h f hall hw x ((R.contact_mem _).mp hx)
  · intro h f hr hw x hx
    apply h f (R.fixed_iff.mpr ⟨hw,hr.links⟩) (fun t ht _ => hr.ring t ht) _ x
      ((R.contact_mem _).mpr hx)
    rw [← he]
    exact hr.ring d.ring hd.1.1

def slotsOf (B : Board) (L : List ℕ) := L.flatMap fun t => (List.range (B.size t)).map (B.pos t)

theorem all_slots : slotsOf R.B R.B.rings = R.B.slots := by
  simp [slotsOf, Board.slots,Board.positions,List.map_flatMap,Function.comp_def,Board.point]

theorem parts {d : Move} (hd : d.Valid R.B) (b : ℕ → Bool) {L : List ℕ}
    (hl : L ⊆ R.B.rings) :
    ∃ E : Wires ℕ, (ends E).Perm (slotsOf R.B L) ∧
      ∀ f, Respects E f ↔ ∀ t ∈ L, Uniform (R.B.size t) (R.B.pos t)
        (Mode.rowAt (R.B.size t) (d.atRing t) (b t)) f := by
  induction L with
  | nil => exact ⟨[],.nil,by simp [Respects]⟩
  | cons t l ih =>
    have ht := hl (List.mem_cons_self (a := t))
    obtain ⟨A,ha,hf⟩ := represents_mode (R.B.long _ ht) (R.B.even _ ht)
      (or_iff_not_imp_left.mpr (hd.odd t)) (hd.1.bound ht) (b t)
    obtain ⟨D,hD,hr⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    refine ⟨rename (R.B.pos t) A ++ D,?_,?_⟩
    · rw [ends_append,rename_ends]
      exact (ha.map _).append hD
    · intro f
      rw [respects_append,rename_respects,hf,hr,List.forall_mem_cons]
      rfl

theorem env_list {d : Move} (hd : d.Valid R.B) (b : ℕ → Bool) {i : ℕ} (hi : i ∈ R.B.rings) :
    ∃ E : Wires ℕ, (ends E ++ (List.range (R.B.size i)).map (R.B.pos i)).Perm
      (R.contacts ++ R.contacts) ∧
      ∀ r, R.Env d b i r ↔ ∀ f, Respects E f →
        Uniform (R.B.size i) (R.B.pos i) r f → Within R.contacts f (f 0) := by
  have hn : R.B.rings.Nodup :=
    List.nodup_cons.mpr ⟨fun hc => R.B.child_ne hc rfl,R.shape.nodup⟩
  have hp := List.perm_cons_erase hi
  have hs : (slotsOf R.B (R.B.rings.erase i) ++
      (List.range (R.B.size i)).map (R.B.pos i)).Perm R.B.slots := by
    rw [← R.all_slots]
    apply List.perm_append_comm.trans
    change (slotsOf R.B (i :: R.B.rings.erase i)).Perm _
    exact hp.symm.flatMap (fun _ _ => List.Perm.refl _)
  obtain ⟨D,hD,hr⟩ := R.parts hd b (L := R.B.rings.erase i) List.erase_subset
  refine ⟨R.fixed ++ D,?_,?_⟩
  · rw [ends_append,List.append_assoc]
    exact (List.Perm.append_left _ ((hD.append_right _).trans hs)).trans R.fixed_ends
  · intro r
    simp only [Env,respects_append,hr,hn.mem_erase_iff]
    constructor
    · rintro h f ⟨hw,hf⟩
      exact h f hw (fun t ht ht' => hf _ ⟨ht',ht⟩)
    · intro h f hw hf
      exact h f ⟨hw,fun t ht => hf t ht.2 ht.1⟩

/-- Change from natural labels to the finite subtype of declared contacts.
This is a proof-only conversion and does not enter the graph algorithm. -/
theorem env_finite {d : Move} (hd : d.Valid R.B) (b : ℕ → Bool) {i : ℕ} (hi : i ∈ R.B.rings) :
    let V := {x // x ∈ R.contacts}
    ∃ (loc : ℕ → V) (E : Wires V), Context (R.B.size i) loc E ∧
      ∀ r, R.Env d b i r ↔ Pass (R.B.size i) loc E r := by
  classical
  obtain ⟨D,hD,hr⟩ := R.env_list hd b hi
  let V := {x // x ∈ R.contacts}
  have h0 : 0 ∈ R.contacts := List.mem_append_right _ R.B.zero_core
  let v0 : V := ⟨0,h0⟩
  let tag : ℕ → V := fun x => if hx : x ∈ R.contacts then ⟨x,hx⟩ else v0
  have htag (x : ℕ) (hx : x ∈ R.contacts) : (tag x).val = x := by simp [tag,hx]
  have inv (x : V) : tag x.val = x := Subtype.ext (htag _ x.property)
  have hc : (R.contacts.map tag).Perm (Finset.univ : Finset V).toList := by
    apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
    · intro x; exact iff_of_true (List.mem_map.mpr ⟨x.val,x.property,inv x⟩) (by simp)
    · apply List.Nodup.map_on _ R.contacts_nd
      intro x hx y hy he
      exact (htag x hx).symm.trans ((congrArg Subtype.val he).trans (htag y hy))
  refine ⟨tag ∘ R.B.pos i,rename tag D,?_,?_⟩
  · unfold Context
    rw [rename_ends]
    have hh := hD.map tag
    rw [List.map_append,List.map_append] at hh
    apply List.Perm.trans _ (hc.append hc)
    simpa only [List.map_append,List.map_map] using hh
  · intro r
    rw [hr]
    constructor
    · intro h f hf hu x y
      have ht := h (f ∘ tag) ((rename_respects _ _ _).mp hf) hu
      have eq (z : V) : f z = f (tag 0) := by
        simpa only [Function.comp_apply,inv] using ht z.val z.property
      exact (eq x).trans (eq y).symm
    · intro h f hf hu x hx
      let g : Color V := fun z => f z.val
      have ht (x : ℕ) (hx : x ∈ R.contacts) : (g ∘ tag) x = f x := congrArg f (htag x hx)
      have hw : Respects (rename tag D) g := by
        rw [rename_respects]
        apply (Pairing.respects_congr (g := f) _).mpr hf
        intro u hm
        have hu' := hD.mem_iff.mp (List.mem_append_left _ hm)
        exact ht _ (by simpa using hu')
      have hp : Uniform (R.B.size i) (tag ∘ R.B.pos i) r g := by
        intro u v huv hv hrow
        change (g ∘ tag) _ = (g ∘ tag) _
        rw [ht _ (List.mem_append_right _ (R.B.pos_mem hi (by omega : u < R.B.size i))),
            ht _ (List.mem_append_right _ (R.B.pos_mem hi hv))]
        exact hu _ _ huv hv hrow
      exact h g hw hp ⟨x,hx⟩ v0

theorem active_iff {d : Move} (hd : d.Valid R.B) (b : ℕ → Bool) (hs : d.slot ≠ 0) :
    R.Accept d b ↔ ¬ (R.Env d b d.ring (row (R.B.size d.ring) (d.slot-1)) ↔
                       R.Env d b d.ring (row (R.B.size d.ring) (d.slot+1))) := by
  have hi := hd.1.1
  obtain ⟨loc,E,hc,hr⟩ := R.env_finite hd b hi
  rw [R.accept_env hd b,hr,hr,hr,Mode.rowAt,ite_eq_right hs]
  exact exit_xor (R.B.long _ hi) (R.B.even _ hi) (hd.2.resolve_left hs) hd.1.2.1 hc

end SmithOdd.Hub.Raw
