module
public import SmithOdd.HubLocal

/-! Isolation of a block visit. The two framing steps at each end let
a local matching use pivot 0 without changing the other blocks. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network

variable {n a e f : ℕ} {W U cmds : Wiring}

/-- In a resting block the left exterior contact substitutes for pivot 0. -/
def localName (a i : ℕ) := if i = 0 then a else i

def Stores (W : Wiring) (a : ℕ) (U : Wiring) : Prop :=
  ∀ i ∈ ends U, partner (localName a i) W = localName a (partner i U)

theorem Stores.replace {V R : Wiring} (hs : Stores W a U) (hm : SameMates U V)
    (he : (ends U).Perm (ends V)) (hr : ∀ i ∈ ends U, partner (localName a i) R =
      partner (localName a i) W) : Stores R a V := by
  intro i hi
  have h := he.mem_iff.mpr hi
  rw [hr i h,hs i h,hm i]

theorem Stores.unchanged {R : Wiring} (hs : Stores W a U)
    (ha : partner a R = partner a W) (hr : ∀ i ∈ ends U, i ≠ 0 → partner i R = partner i W) :
    Stores R a U := by
  refine hs.replace (.refl _) (.refl _) ?_
  intro i hi
  by_cases h : i = 0
  · simpa [localName,h] using ha
  · simpa [localName,h] using hr i hi h

structure Separated (a e f : ℕ) (U : Wiring) : Prop where
  ext : [0,1,a,e,f].Nodup
  spacer : 1 ∉ ends U
  left : a ∉ ends U
  right : e ∉ ends U
  beyond : f ∉ ends U

theorem Separated.run (hd : Separated a e f U) (hu : Sparse U)
    (hl : legalWord U cmds = true) : Separated a e f (cmds.foldl step U) := by
  have he := (hu.run hl).2.1
  exact ⟨hd.ext,fun h => hd.spacer (he.mem_iff.mp h),fun h => hd.left (he.mem_iff.mp h),
    fun h => hd.right (he.mem_iff.mp h),fun h => hd.beyond (he.mem_iff.mp h)⟩

theorem Separated.fresh (hd : Separated a e f U) (hu : Sparse U) :
    [0,1,a,partner 0 U,e,f].Nodup := by
  have hb := (endpoints (partner_mem hu.zero)).2
  have h := hu.ne hu.zero
  obtain ⟨he,h1,ha,hr,hf⟩ := hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at he ⊢
  grind

theorem Stores.start (hs : Stores W a U) (hu : Sparse U) : partner a W = partner 0 U := by
  simpa [localName,hu.ne hu.zero] using hs 0 hu.zero

theorem Stores.enter (hs : Stores W a U) (hw : Matches n W) (hu : Sparse U)
    (hp : partner 0 W = 1) (he : partner e W = f) (hd : Separated a e f U) :
    let V := entry W a e
    Matches n V ∧ Tracks V U ∧
      ∀ i, i ∉ [0,1,a,e,f] → i ∉ ends U → partner i V = partner i W := by
  have ha := hs.start hu
  have hn := hd.fresh hu
  obtain ⟨hl,hb,_,_,hr⟩ := switch_three hw hp ha he hn
  have hv := run_matches hw hl
  simp only [List.foldl_cons,List.foldl_nil] at hv
  have hf := hd.beyond
  have he' := hd.right
  have h1 := hd.spacer
  have ha' := hd.left
  simp only [entry,he,ha]
  refine ⟨hv,?_,?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · exact h0 ▸ hb
    by_cases h : i = partner 0 U
    · have hneq := hu.ne hu.zero
      rw [h,partner_inv hu.nodup hu.zero,mate_back hv (Ne.symm hneq) hb]
    have hn0 : partner i U ≠ 0 := fun hh => h (by
      have hh' := partner_inv hu.nodup hi
      rw [hh] at hh'
      exact hh'.symm)
    rw [hr]
    · simpa [localName,h0,hn0] using hs i hi
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      grind
  · intro i hi hni
    have hm := (endpoints (partner_mem hu.zero)).2
    apply hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
    grind

theorem visit_local (hs : Stores W a U) (hw : Matches n W) (hu : Sparse U)
    (hp : partner 0 W = 1) (he : partner e W = f) (hd : Separated a e f U)
    (hl : legalWord U cmds = true) :
    let word := compile W (visit a e cmds)
    let R := word.foldl step W
    word = [(e,f),(partner 0 U,a)] ++ cmds ++ [(e,a),(1,f)] ∧
    legalWord W word = true ∧ partner 0 R = 1 ∧ partner e R = f ∧
    Stores R a (cmds.foldl step U) ∧
    (∀ i, i ≠ a → i ∉ ends U → partner i R = partner i W) ∧
    inverse (entry W a e) cmds = inverse U cmds := by
  let V := entry W a e
  let T := cmds.foldl step U
  let G := cmds.foldl step V
  let R := (compile W (visit a e cmds)).foldl step W
  obtain ⟨hv,ht,hr⟩ := hs.enter hw hu hp he hd
  obtain ⟨hgl,hgt,hinv⟩ := ht.run hv hu hl
  obtain ⟨ht',hperm,hsub⟩ := hu.run hl
  have hb : partner 0 G = partner 0 T := hgt 0 ht'.zero
  have hd' := hd.run hu hl
  have hT : Sparse T := ht'
  have hm : partner 0 T ∈ ends T := (endpoints (partner_mem ht'.zero)).2
  obtain ⟨hword,hlegal,h0,hef,ha,hrest⟩ :=
    visit_spec hw hp (hs.start hu) he (hd.fresh hu) hgl
      (fun h => hd.spacer (hsub h)) (fun h => hd.right (hsub h))
  have hrm := run_matches hw hlegal
  have ha' : partner a R = partner 0 T := ha.trans hb
  have hfix (i : ℕ) (hi : i ∉ [0,1,a,partner 0 T,e,f]) : partner i R = partner i G := by
    apply hrest
    rw [← hb] at hi
    exact hi
  refine ⟨hword,hlegal,h0,hef,?_,?_,hinv⟩
  · intro i hi
    change i ∈ ends T at hi
    change partner (localName a i) R = localName a (partner i T)
    by_cases h : i = 0
    · simp [localName,h,ha',hT.ne hT.zero]
    by_cases h' : i = partner 0 T
    · have hne : a ≠ partner 0 T := fun heq => hd'.left (heq.symm ▸ hm)
      simp only [localName,h',hT.ne hT.zero,ite_false,partner_inv hT.nodup hT.zero,ite_true]
      exact mate_back hrm hne ha'
    have hn0 : partner i T ≠ 0 := fun hh => h' (by
      have hh' := partner_inv ht'.nodup hi
      rw [hh] at hh'
      exact hh'.symm)
    simp only [localName,h,hn0,ite_false]
    rw [hfix i, hgt i hi]
    have h1 := hd'.spacer
    have hl' := hd'.left
    have he' := hd'.right
    have hf := hd'.beyond
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind
  · intro i hia hi
    have hi0 : i ≠ 0 := fun h => hi (h.symm ▸ hu.zero)
    have hie : e ≠ f := by
      have h := hd.ext
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      tauto
    by_cases h1 : i = 1
    · subst i
      exact (mate_back hrm (by decide) h0).trans (mate_back hw (by decide) hp).symm
    by_cases h2 : i = e
    · subst i
      exact hef.trans he.symm
    by_cases h3 : i = f
    · subst i
      exact (mate_back hrm hie hef).trans (mate_back hw hie he).symm
    have h4 : i ≠ partner 0 T := fun h => hi (hperm.mem_iff.mp (h.symm ▸ hm))
    have h5 : partner i W ≠ 0 := by
      intro h
      exact h1 ((mate_back hw hi0 h).symm.trans hp)
    have h6 : partner i V = partner i W := hr i (by simp [hi0,h1,hia,h2,h3]) hi
    have h7 : partner i G = partner i W :=
      run_away hv hgl hi0 h5 h6 (fun h => hi (hsub h))
    exact (hfix i (by simp [hi0,h1,hia,h2,h3,h4])).trans h7

end SmithOdd.Pairing.Schedule
