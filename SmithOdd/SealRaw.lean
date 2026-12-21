module

public import SmithOdd.Raw
public import SmithOdd.SealPhases

/-! Cutting the provisional wire before global suppression. A surviving
coloring after deleting that wire can have independent colors at the tips.
We prove the resulting test equivalent to connectivity after sealing. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing Function

namespace Raw

variable {R : Raw} {d₀ : Move} {b₀ : ℕ → Bool} (h : R.Accept d₀ b₀)
    {a b : ℕ} (ha : a ∈ R.B.free) (hb : b ∈ R.B.free)
    (hw : (a,b) ∈ R.wires)

def openAt (R : Raw) (a : ℕ) := removeAt a R.wires ++ R.bridges

include ha hb hw in
theorem opening :
    a ≠ b ∧ a ∉ ends (R.openAt a) ∧ b ∉ ends (R.openAt a) ∧
    ∀ g, Respects (R.wires ++ R.bridges) g ↔
      g a = g b ∧ Respects (R.openAt a) g := by
  have he := Pairing.partner_of_mem R.layout.distinct (.inl hw)
  have hm := (Pairing.endpoints (.inl hw)).1
  obtain ⟨hp,ht⟩ := Pairing.extract R.layout.distinct hm
  rw [he] at hp ht
  have hn := hp.nodup_iff.mp R.layout.distinct
  have h₁ : a ∉ ends R.bridges := fun h => R.fresh _ h (R.B.free_core ha)
  have h₂ : b ∉ ends R.bridges := fun h => R.fresh _ h (R.B.free_core hb)
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.1.1,?_,?_,?_⟩
  · simp [openAt,hn.1.2,h₁]
  · simp [openAt,hn.2.1,h₂]
  · intro g
    rw [respects_append,ht,openAt,respects_append,and_assoc]

theorem agree_on_ends {W : Pairing.Wiring} {f g : Color ℕ}
    (hf : Respects W f) (he : ∀ i ∈ ends W, g i = f i) : Respects W g := by
  intro e hm
  rw [he _ (List.mem_flatMap.mpr ⟨e,hm,by simp⟩),
      he _ (List.mem_flatMap.mpr ⟨e,hm,by simp⟩)]
  exact hf e hm

theorem restrict_pair {f : Color ℕ} (hf : Respects (R.wires ++ R.bridges) f) :
    ∀ x ∈ R.B.free, f x = f ((R.paired h).mate x) :=
  (Pairs.respects_iff (Pairs.covers_of_perm (R.projects h).cover) f).mp ((R.projects h).restrict f hf)

include ha hb hw in
theorem direct_pair : (R.paired h).mate a = b := by
  obtain ⟨_,hna,hnb,he⟩ := opening ha hb hw
  let f := fun i => decide (i = a ∨ i = b)
  have ho : Respects (R.openAt a) f := by
    apply agree_on_ends (f := fun _ => false) (fun _ _ => rfl)
    intro i hi
    simp [f,show i ≠ a from fun e => hna (e ▸ hi),show i ≠ b from fun e => hnb (e ▸ hi)]
  have eq := restrict_pair h ((he f).mpr ⟨by simp [f],ho⟩) a ha
  simpa [f,(R.paired h).distinct a ha] using eq

include h ha hb hw in
theorem open_iff (f : Color ℕ) :
    (∃ g, Respects (R.openAt a) g ∧ ∀ i ∈ R.B.core.vertices, g i = f i) ↔
      ∀ x ∈ R.B.free, x ≠ a → x ≠ b → f x = f ((R.paired h).mate x) := by
  obtain ⟨hab,hna,hnb,he⟩ := opening ha hb hw
  have hp := direct_pair h ha hb hw
  let P := R.paired h
  have hq : P.mate b = a := by rw [← hp]; exact P.inverse _ ha
  have hn (x) (hx : x ∈ R.B.free) (hxa : x ≠ a) : P.mate x ≠ b :=
    fun e => hxa ((P.inverse _ hx).symm.trans ((congrArg P.mate e).trans hq))
  constructor
  · rintro ⟨g,hg,hgf⟩ x hx hxa hxb
    let t := update g b (g a)
    have ht : Respects (R.wires ++ R.bridges) t := by
      apply (he _).mpr
      exact ⟨by simp [t,hab],agree_on_ends hg (fun i hi =>
        update_of_ne (show i ≠ b from fun e => hnb (e ▸ hi)) _ _)⟩
    have eq := restrict_pair h ht x hx
    change t x = t (P.mate x) at eq
    rw [← hgf _ (R.B.free_core hx),← hgf _ (R.B.free_core (P.closed _ hx))]
    simpa [t,hxb,hn x hx hxa] using eq
  · intro hf
    let t := update f b (f a)
    have ht : ∀ x ∈ R.B.free, t x = t (P.mate x) := by
      intro x hx
      by_cases h1 : x = a
      · subst x; simp [t,P,hp,hab]
      by_cases h2 : x = b
      · subst x; rw [hq]; simp [t,hab]
      simp only [t,update_of_ne h2,update_of_ne (hn x hx h1)]
      exact hf x hx h1 h2
    obtain ⟨g,hg,hgt⟩ := R.extend h ht
    refine ⟨update g b (f b),agree_on_ends ((he g).mp hg).2
      (fun i hi => update_of_ne (show i ≠ b from fun e => hnb (e ▸ hi)) _ _),?_⟩
    intro i hi
    by_cases h1 : i = b
    · simp [h1]
    · simp [h1,hgt i hi,t]

end Raw

namespace Seal
open Paired
variable {P : Paired} {k l : ℕ} (hk : k ∈ P.B.children)
    (hh : ChordParity.Layout (P.B.size k) l (l+6))
    (pair : P.mate (P.B.pos k l) = P.B.pos k (l+6))

local notation "D" => atChild P k l (l+6) hk hh pair

/-- All physical ring and parent edges that the matching leaves intact. -/
structure Kept (B : Board) (t : Marks) (f : Color ℕ) : Prop where
  horiz : ∀ i ∈ B.rings, ∀ v < B.size i, t.bit i v = false →
    f (B.pos i v) = f (B.pos i (B.next i v))
  vert : ∀ i ∈ B.rings, t.link i = false → f (B.parent i) = f (B.pos i 0)

theorem kept_iff {B : Board} {t : Marks} {m : ℕ → ℕ → Prop}
    (h : B.Records t m) (f : Color ℕ) :
    Kept B t f ↔ ∀ x y, B.core.toSimpleGraph.Adj x y → ¬m x y → f x = f y := by
  constructor
  · intro H
    have step {x y : ℕ} (he : (x,y) ∈ B.core.edges) (hn : ¬m x y) : f x = f y := by
      rcases (B.has_edge _ _).mp he with ⟨i,hi,v,hv,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
      · exact H.horiz _ hi _ hv (Bool.eq_false_iff.mpr (mt (h.horiz _ hi _ hv).mpr hn))
      · exact H.vert _ hi (Bool.eq_false_iff.mpr (mt (h.vert _ hi).mpr hn))
    intro x y hxy hn
    rcases (Cslib.Complexity.Graph.toSimpleGraph_adj.mp hxy).2 with he|he
    · exact step he hn
    · exact (step he (mt h.symm hn)).symm
  · intro H
    constructor
    · intro i hi v hv ht
      exact H _ _ (B.ring_adj hi hv) (by simp [h.horiz _ hi _ hv,ht])
    · intro i hi ht
      exact H _ _ (B.link_adj hi) (by simp [h.vert _ hi,ht])

theorem extra_iff (j : ℕ) (b : ℕ → Bool) (f : Color ℕ) :
    let r := extra P.B k l j b
    (D).wiring.layout.CoreRespects r.port r.missing f ↔
      Kept P.B (extraMarks k l j b) f ∧
      ∀ x ∈ P.B.free, x ≠ P.B.pos k l → x ≠ P.B.pos k (l+6) →
        f (endAt (P.B.pos k j) x) = f (endAt (P.B.pos k j) (P.mate x)) := by
  let u := P.B.pos k j
  let m := (state (P.B.write u (extraMarks k l j b))).missing
  have hr := P.B.records_write u (extraMarks k l j b)
  have h₁ : (D).i = Paired.port (P.B.pos k l) := rfl
  have h₂ : (D).j = Paired.port (P.B.pos k (l+6)) := by
    change Paired.port (P.mate (base (Paired.port (P.B.pos k l)))) = _
    rw [base_port,pair]
  have h₃ (x : ℕ) : Paired.port x ∈ (D).wiring.layout.ports ↔
      x ∈ P.B.free ∧ x ≠ P.B.pos k l ∧ x ≠ P.B.pos k (l+6) := by
    rw [(D).port_iff,h₁,h₂]; simp only [ne_eq,port_inj]; exact and_congr P.layout_ports Iff.rfl
  have h₄ (x : ℕ) :
      (D).wiring.layout.tie (Paired.port u) (Paired.port x) = endAt u x := P.tie_port _ _
  have h₅ (x : ℕ) :
      (D).wiring.layout.mate (Paired.port x) = Paired.port (P.mate x) := P.mate_port _
  have hna : ¬P.B.core.toSimpleGraph.Adj (P.B.pos k l) (P.B.pos k (l+6)) := by
    rw [← atLeft hk hh pair,← atRight hk hh pair]; exact (D).missing
  dsimp only
  rw [kept_iff hr]
  constructor
  · rintro ⟨hi,hp⟩
    constructor
    · intro x y hadj hn
      have hc := (P.B.neigh.mpr hadj)
      have hc' := (P.B.neigh.mpr hadj.symm)
      have hx := (mem_neighborhood.mp hc').1
      have hy := (mem_neighborhood.mp hc).1
      apply hi _ (P.layout_core.mpr hx) _ (P.layout_core.mpr hy)
        (((D).core_adj (P.layout_core.mpr hx) (P.layout_core.mpr hy)).mpr
          (.inl ((P.layout_adj hx hy).mpr hadj)))
      rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hn h
      · exact hna hadj
      · exact hna hadj.symm
    · intro x hx hl hr'
      have he := hp _ ((h₃ x).mpr ⟨hx,hl,hr'⟩)
      change f ((D).wiring.layout.tie (Paired.port u) (Paired.port x)) = f ((D).wiring.layout.tie (Paired.port u) _) at he
      rw [h₅,h₄,h₄] at he
      exact he
  · rintro ⟨hi,hp⟩
    constructor
    · intro x hx y hy he hn
      change ¬ (m x y ∨ _) at hn
      rcases ((D).core_adj hx hy).mp he with h|h|h
      · exact hi _ _ ((P.layout_adj (P.layout_core.mp hx) (P.layout_core.mp hy)).mp h)
          (fun e => hn (.inl e))
      · rw [atLeft hk hh pair,atRight hk hh pair] at h
        exact (hn (.inr (.inl h))).elim
      · rw [atLeft hk hh pair,atRight hk hh pair] at h
        exact (hn (.inr (.inr h))).elim
    · intro z hz
      have hz' : z ∈ P.ports := List.mem_toFinset.mp ((D).port_iff.mp hz).1
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz'
      obtain ⟨hx,hl,hr'⟩ := (h₃ _).mp hz
      change f ((D).wiring.layout.tie (Paired.port u) _) = f ((D).wiring.layout.tie (Paired.port u) _)
      rw [h₅,h₄,h₄]
      exact hp _ hx hl hr'

end Seal

namespace Raw
variable {R : Raw} {d₀ : Move} {b₀ : ℕ → Bool} (h : R.Accept d₀ b₀)

def Test (R : Raw) (W : Pairing.Wiring) (z : ℕ) (t : Marks) :=
  ∀ f, Seal.Kept R.B t f → Respects W (f ∘ Paired.endAt z) →
    Within R.B.core.vertices f (f 0)

theorem Test.transfer {W : Pairing.Wiring} {z : ℕ} {t : Marks} {f : Color ℕ}
    (hT : R.Test W z t) (hz : z ∈ R.B.core.vertices) (hK : Seal.Kept R.B t f)
    (he : ∃ g, Respects W g ∧ ∀ i ∈ R.B.core.vertices, g i = (f ∘ Paired.endAt z) i) :
    Within R.B.core.vertices f (f 0) := by
  obtain ⟨g,hg,hgf⟩ := he
  let u := fun i => if i ∈ R.B.core.vertices then f i else g i
  have hu (i : ℕ) (hi : i ∈ R.B.core.vertices) : u i = f i := ite_eq_left hi
  have hu' : u ∘ Paired.endAt z = g := by
    funext i
    by_cases hi : i ∈ R.B.core.vertices
    · rw [hgf i hi,Function.comp_apply,Function.comp_apply]
      exact hu _ (by unfold Paired.endAt; split; exact R.B.zero_core; exact hi)
    · have he : i ≠ z := fun e => hi (e ▸ hz)
      simp [Paired.endAt,he,u,hi]
  have hk : Seal.Kept R.B t u := by
    constructor
    · intro i hi v hv hv'
      rw [hu _ (R.B.pos_mem hi hv),hu _ (R.B.pos_mem hi (R.B.next_lt hv))]
      exact hK.horiz _ hi _ hv hv'
    · intro i hi ht
      rw [hu _ (R.B.parent_mem hi),hu _ (R.B.pos_mem hi (R.B.zero_lt hi))]
      exact hK.vert _ hi ht
  have hh := hT u hk (hu'.symm ▸ hg)
  intro i hi
  rw [← hu i hi,← hu 0 R.B.zero_core]
  exact hh _ hi

theorem test_iff {d : Move} (hd : d.Free R.B) (b : ℕ → Bool) :
    (R.paired h).Accepts d b ↔
    R.Test (R.wires ++ R.bridges) (d.label R.B) (d.marks b) := by
  constructor
  · intro hs f hk hw i hi
    exact hs f ⟨hk.horiz,hk.vert,restrict_pair h hw⟩ _ hi _ R.B.zero_core
  · intro ht f hf x hx y hy
    have hw := R.extend h (f := f ∘ Paired.endAt (d.label R.B)) hf.wires
    have hc := ht.transfer (R.B.free_core hd.mem) (f := f) ⟨hf.horiz,hf.vert⟩ hw
    exact (hc _ hx).trans (hc _ hy).symm

variable {k l : ℕ} (hk : k ∈ R.B.children)
    (hh : ChordParity.Layout (R.B.size k) l (l+6))
    (hw : (R.B.pos k l,R.B.pos k (l+6)) ∈ R.wires)

include hk hh hw in
theorem tips : (R.paired h).mate (R.B.pos k l) = R.B.pos k (l+6) := by
  have h₁ := hh.left
  have h₂ := hh.inside
  have h₃ := R.B.child_ne hk
  exact direct_pair h ((R.B.pos_free (R.B.child hk) (by omega)).mpr
    ⟨by omega,by tauto⟩) ((R.B.pos_free (R.B.child hk) h₂).mpr ⟨by omega,by tauto⟩) hw

local notation "D" => Seal.atChild (R.paired h) k l (l+6) hk hh (tips h hk hh hw)

/-- Evaluate one of the three extra rows *before* splicing the wires. -/
def ExtraTest (R : Raw) (k l j : ℕ) (b : ℕ → Bool) :=
  R.Test (R.openAt (R.B.pos k l)) (R.B.pos k j) (Seal.extraMarks k l j b)

theorem extra_test_iff {j : ℕ} (hj : j < R.B.size k) (b : ℕ → Bool) :
    let r := Seal.extra R.B k l j b
    (D).wiring.layout.CoreJoined r.port r.missing ↔ R.ExtraTest k l j b := by
  have h₁ := hh.left
  have h₂ := hh.inside
  have h₃ := R.B.child_ne hk
  have ha : R.B.pos k l ∈ R.B.free :=
    (R.B.pos_free (R.B.child hk) (by omega)).mpr ⟨by omega,by tauto⟩
  have hb : R.B.pos k (l+6) ∈ R.B.free :=
    (R.B.pos_free (R.B.child hk) h₂).mpr ⟨by omega,by tauto⟩
  have he (f : Color ℕ) := open_iff h ha hb hw (f ∘ Paired.endAt (R.B.pos k j))
  have hr (f : Color ℕ) := Seal.extra_iff (P := R.paired h) hk hh (tips h hk hh hw) j b f
  constructor
  · intro H f hf hg i hi
    have hx := (he f).mp ⟨_,hg,fun _ _ => rfl⟩
    exact H f ((hr f).mpr ⟨hf,hx⟩) i ((R.paired h).layout_core.mpr hi)
      0 ((R.paired h).layout_core.mpr R.B.zero_core)
  · intro H f hf x hx y hy
    obtain ⟨hu,hv⟩ := (hr f).mp hf
    have hc := Test.transfer H (R.B.pos_mem (R.B.child hk) hj) hu ((he f).mpr hv)
    exact (hc _ ((R.paired h).layout_core.mp hx)).trans
      (hc _ ((R.paired h).layout_core.mp hy)).symm

theorem cuts_iff :
    Seal.Cuts (P := R.paired h) hk hh (tips h hk hh hw) ↔
      ∀ j, j = l+1 ∨ j = l+3 ∨ j = l+5 → ∀ b, ¬R.ExtraTest k l j b := by
  have hi := hh.inside
  unfold Seal.Cuts
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  apply forall_congr'; intro b
  exact not_congr (extra_test_iff h hk hh hw (by omega : j < R.B.size k) b)

end Raw
end SmithOdd.Hub
