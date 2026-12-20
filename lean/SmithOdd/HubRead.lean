module
public import SmithOdd.HubAnchor

/-! An open read has the precise eight-contact exterior required by
its storage word. The active block and the open block may coincide. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function Tape

variable {n i j k x u : ℕ} {W U Z : Wiring} {s : Bank} {D : ℕ → Prop}
    {B : Address} {d : Bank} {g : Color ℕ} {q : Bool} {m : Store.Mode}

structure Read (n : ℕ) (D : ℕ → Prop) (B : Address) (s : Bank) (i u : ℕ)
    (m : Store.Mode) (j x : ℕ) (d : Bank) (Z : Wiring) : Prop where
  line : Line n D B d
  block : D j
  gap : Gap B j x Z
  same : j = i → m.1 = true ∧ Special (B i).1 (B i).2 u x (s i) Z
  other : j ≠ i → m = (false,decide ((B j).2 ≤ (B i).1)) ∧ Dormant (B j).2 x (s j) Z

theorem Read.oriented (h : Read n D B s i u m j x d Z) (hv : Entered n D B s W i u)
    (ha : LocalAnchor n D d j x u W Z) (hw : WireData n D d j Z g)
    (hc : Respects W (crossed 0 u g q)) :
    Respects (Store.outside m) (Hub.Memory.eight x g q) := by
  obtain ⟨h1,hz,hd,he⟩ := hw
  have hj := h.block
  have l := h.line
  have hi := hv.active
  have hg := h.gap
  have hshift := orientation l hi hj h1 (fun k hk hki hkj =>
    hv.end_color l hc hk hki (he k hk hkj)) ((hv.finish_color l hc).trans hz) (hv.tie_color l hc)
  by_cases hji : j = i
  · obtain ⟨hm,hs⟩ := h.same hji
    subst j
    rw [ite_eq_left rfl] at hshift
    have hl := hs (hv.anchored l hg ha) _ _ (hv.main_color l hc) hd
    rw [hshift] at hl
    simpa [Store.outside,hm,Hub.Memory.eight,Respects] using hl
  obtain ⟨hm,hs⟩ := h.other hji
  have heq := hv.main_end l hc (he _ hi (Ne.symm hji))
  have hh : Respects Z (pull (redirect B i (B j).1) g) := by
    apply (respects_congr _).mpr hd
    intro z hz
    have hz0 : z ≠ 0 := by have := hg.bound z hz; omega
    simp [pull,localName,hz0]
  have hp := hs _ (hv.other_color l hc hj hji) hh
  have hx := hg.lower
  have hs' := l.span j hj
  simp only [pull,comp_apply,localName,show x ≠ 0 by omega,show (B j).2 ≠ 0 by omega,
    Nat.succ_ne_zero,ite_false,ite_true] at hp
  rw [ite_eq_right hji,heq] at hshift
  rw [hm]
  by_cases hprior : (B j).2 ≤ (B i).1
  · rw [ite_eq_left hprior] at hshift
    simp [Store.outside,Hub.Memory.eight,Respects,hprior]
    grind
  · rw [ite_eq_right hprior] at hshift
    simp [Store.outside,Hub.Memory.eight,Respects,hprior]
    grind

variable {T : Table} {P Q : List Event} {t : Event}
  {M : Hub.Memory} {b : ℕ → Bool} {A R : List ℕ}

def HoleData (M : Hub.Memory) (y : ℕ) (b : ℕ → Bool) (A R : List ℕ) (g : Color ℕ) :=
  Respects M.fixed g ∧ (∀ z ∈ M.children, z ≠ y → Respects (M.supplies z (b z)) g) ∧
    Respects (Hub.Memory.readList A true) g ∧ Respects (Hub.Memory.readList R false) g

structure Placed (M : Hub.Memory) (y : ℕ) (b : ℕ → Bool)
    (n : ℕ) (D : ℕ → Prop) (B : Address) (s : Bank) (i u : ℕ) : Prop where
  reads : ∀ A x R, M.occ y = A ++ x :: R →
    ∃ j d Z, Read n D B s i u (M.mode y x) j x d Z ∧
      ∀ g, HoleData M y b A R g ↔ WireData n D d j Z g

theorem Placed.oriented {y : ℕ} (h : Placed M y b n D B s i u) (hv : Entered n D B s W i u)
    (hn : M.root.n = n) (hx : ∀ g q, M.Cross y g q ↔ Respects W (crossed 0 u g q)) :
    M.Oriented y b := by
  intro A x R he ha g q hgr
  obtain ⟨j,d,Z,hr,hd⟩ := h.reads A x R he
  have hm (g : Color ℕ) (q : Bool) : M.OpenRead y b A R g q ↔
      WireData n D d j Z g ∧ Respects W (crossed 0 u g q) := by
    rw [← hd,← hx]
    exact ⟨fun t => ⟨⟨t.fixed,t.others,t.before,t.after⟩,t.cross⟩,
      fun ⟨⟨h1,h2,h3,h4⟩,hc⟩ => ⟨h1,hc,h2,h3,h4⟩⟩
  obtain ⟨h1,h2⟩ := (hm g q).mp hgr
  apply hr.oriented hv _ h1 h2
  intro f v hw hc hf
  rw [← hn]
  exact (ha _ _ ((hm f v).mpr ⟨hw,hc⟩) hf).1

theorem Plan.oriented (p : Plan n W D T B (P ++ t :: Q)) (hm : M.root = p.root)
    (h : Line n D B d)
    (hr : Placed M (marker B (beforeJobs T P t)) b n D B
      (middle T t (rev t)) (main t) (distinguished T t).1) :
    M.Oriented (marker B (beforeJobs T P t)) b := by
  apply hr.oriented (p.interior h) (by rw [hm]; rfl)
  intro g q
  obtain ⟨k,hk,he,ht,_⟩ := p.boundary
  have hrow : p.root.row (k+1) = p.root.inner k := by
    unfold Hub.Word.row displayed atRow Hub.Word.inner
    rw [ite_eq_right (by omega : k+1 ≠ 0),
      ite_eq_left (by omega : k+1 ≤ p.root.cmds.length+1),Nat.add_sub_cancel]
  have hb : (batch B (beforeJobs T P t)).length+2 = k+1 := by unfold marker at he; omega
  simp only [Hub.Memory.Cross,hm,he,show (2*k+3-3)/2 = k by omega,hb,hrow,ht]

end SmithOdd.Pairing.Schedule
