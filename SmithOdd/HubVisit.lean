module
public import SmithOdd.HubSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Visit a block using the two pivot commands at each end. A block
may be reentered with an arbitrary current left contact. -/
@[expose] public section

namespace SmithOdd.Pairing

open Network Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {n x y a b e f : ℕ} {W cmds : Wiring}

theorem mate_back (hw : Matches n W) (hxy : x ≠ y) (h : partner x W = y) :
    partner y W = x := by
  have hm : x ∈ ends W := by_contra fun hx => hxy ((absent hx).2.symm.trans h)
  rw [← h,partner_inv hw.nodup hm]

theorem step_away (hw : Matches n W) (hl : legal W (a,b) = true)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : partner x W = y)
    (ha : a ≠ x) (hb : b ≠ x) : partner x (step W (a,b)) = y := by
  have h0 : partner 0 W ≠ x := by
    intro hp
    exact hy (h.symm.trans (mate_back hw hx.symm hp))
  rw [mate_after hw hl]
  simp [hx,Ne.symm ha,Ne.symm h0,Ne.symm hb,h]

theorem run_away (hw : Matches n W) (hl : legalWord W cmds = true)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : partner x W = y) (ha : x ∉ ends cmds) :
    partner x (cmds.foldl step W) = y := by
  induction cmds generalizing W with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨u,v⟩ := c
    change x ∉ u :: v :: ends cs at ha
    simp only [List.mem_cons,not_or] at ha
    rw [legalWord,Bool.and_eq_true] at hl
    exact ih (legal_step hw hl.1).1 hl.2 (step_away hw hl.1 hx hy h
      (Ne.symm ha.1) (Ne.symm ha.2.1)) ha.2.2

/-- Each entry or exit transforms three pairs, leaving all other mates unchanged. -/
theorem switch_three (hw : Matches n W) (h0 : partner 0 W = x) (ha : partner a W = b)
    (he : partner e W = f) (hd : [0,x,a,b,e,f].Nodup) :
    let U := step (step W (e,f)) (b,a)
    legalWord W [(e,f),(b,a)] = true ∧ partner 0 U = b ∧ partner x U = f ∧ partner e U = a ∧
      ∀ i, i ∉ [0,x,a,b,e,f] → partner i U = partner i W := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  have hl : legal W (e,f) = true := by simp [legal,he]; grind
  have hb : partner b W = a := mate_back hw (by grind) ha
  have hl' : legal (step W (e,f)) (b,a) = true := by
    simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,mate_after hw hl]
    grind
  have hm := (legal_step hw hl).1
  refine ⟨by simp [legalWord,hl,hl'],?_,?_,?_,?_⟩
  · simp [mate_after hm hl']
  · rw [mate_after hm hl',mate_after hw hl,mate_after hw hl]
    grind
  · rw [mate_after hm hl',mate_after hw hl,mate_after hw hl]
    grind
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    rw [mate_after hm hl',mate_after hw hl,mate_after hw hl]
    grind

namespace Schedule

def visit (a e : ℕ) (cmds : Wiring) : Script :=
  fromLabel e :: toLabel a :: (cmds.map plain ++ [plain (e,a),fromLabel 1])

def entry (W : Wiring) (a e : ℕ) :=
  step (step W (e,partner e W)) (partner a W,a)

theorem visit_poly {α : Type} {enc : α ↪ List Bool} {a e : α → ℕ} {cmds : α → Wiring}
    (ha : ComputableInPolyTime a enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hc : ComputableInPolyTime cmds enc encEdgeList) :
    ComputableInPolyTime (fun x => visit (a x) (e x) (cmds x)) enc encScript := by
  have hp : ComputableInPolyTime plain Hub.encPair encOp := by unfold plain; fun_prop
  have hm := (ComputableInPolyTime.map hp).comp hc
  unfold visit fromLabel toLabel
  have h1 : ComputableInPolyTime (fun x => plain (e x,a x)) enc encOp := hp.comp (he.prod ha)
  fun_prop

@[simp] theorem visit_length (a e : ℕ) (cmds : Wiring) :
    (visit a e cmds).length = cmds.length + 4 := by simp [visit]

theorem visit_spec (hw : Matches n W) (hp : partner 0 W = 1)
    (ha : partner a W = b) (he : partner e W = f) (hd : [0,1,a,b,e,f].Nodup)
    (hl : legalWord (entry W a e) cmds = true)
    (h1 : 1 ∉ ends cmds) (hr : e ∉ ends cmds) :
    let V := cmds.foldl step (entry W a e)
    let word := compile W (visit a e cmds)
    let R := word.foldl step W
    word = [(e,f),(b,a)] ++ cmds ++ [(e,a),(1,f)] ∧ legalWord W word = true ∧
    partner 0 R = 1 ∧ partner e R = f ∧ partner a R = partner 0 V ∧
    ∀ i, i ∉ [0,1,a,partner 0 V,e,f] → partner i R = partner i V := by
  let U := entry W a e
  let V := cmds.foldl step U
  have hu : U = step (step W (e,f)) (b,a) := by simp only [U,entry,ha,he]
  obtain ⟨hin,h0,hf,hea,_⟩ := switch_three hw hp ha he hd
  rw [← hu] at h0 hf hea
  have hw' : Matches n U := hu.symm ▸ run_matches hw hin
  have hv := run_matches hw' hl
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  have hfv : partner 1 V = f := run_away hw' hl (by decide) (by grind) hf h1
  have hev : partner e V = a := run_away hw' hl (by grind) (by grind) hea hr
  have hfa := mate_back hv (by grind) hfv
  have hba := mate_back hv (by grind) hev
  have hpos : 0 < n := by
    have hmem : 0 ∈ ends W := by_contra fun h => by have := (absent h).2; omega
    exact hw.mem.mp hmem
  have hne : 0 ≠ partner 0 V := by
    intro hh
    have hpair := partner_mem (hv.mem.mpr hpos)
    rw [← hh] at hpair
    have hnd := (List.nodup_flatMap.mp hv.nodup).1 _ (hpair.elim id id)
    exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
  have hback := partner_inv hv.nodup (hv.mem.mpr hpos)
  have hd' : [0,partner 0 V,f,1,e,a].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind
  obtain ⟨hout,h01,hnew,hef,hrest⟩ := switch_three hv rfl hfa hev hd'
  have hla : legal V (e,a) = true := (Bool.and_eq_true _ _).mp hout |>.1
  have h1out : partner 1 (step V (e,a)) = f :=
    step_away hv hla (by decide) (by grind) hfv (by grind) (by grind)
  have hle : legal W (e,f) = true := (Bool.and_eq_true _ _).mp hin |>.1
  have hin' : partner a (step W (e,f)) = b :=
    step_away hw hle (by grind) (by grind) ha (by grind) (by grind)
  have hex : compile W (visit a e cmds) = [(e,f),(b,a)] ++ cmds ++ [(e,a),(1,f)] := by
    have hleft : resolve W (fromLabel e) = (e,f) := by simp [fromLabel,resolve,he]
    have hright : resolve (step W (e,f)) (toLabel a) = (b,a) := by simp [toLabel,resolve,hin']
    have hlast : resolve (step V (e,a)) (fromLabel 1) = (1,f) := by
      simp [fromLabel,resolve,h1out]
    rw [visit,compile_cons,hleft,compile_cons,hright,← hu,compile_append,compile_map,
        compile_cons,compile_cons,compile_nil]
    change _ :: _ :: (cmds ++ (e,a) :: resolve (step V (e,a)) (fromLabel 1) :: []) = _
    rw [hlast]
    simp
  refine ⟨hex,?_,?_,?_,?_,?_⟩
  · rw [hex,legal_append,legal_append,List.foldl_append,List.foldl_cons,List.foldl_cons,
      List.foldl_nil,← hu]
    exact Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hin,hl⟩,hout⟩
  all_goals simp only [hex,List.foldl_append,List.foldl_cons,List.foldl_nil,← hu]
  · exact h01
  · exact hef
  · exact mate_back (run_matches hv hout) (by grind) hnew
  · intro i hi
    apply hrest
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
    tauto

end Schedule
end SmithOdd.Pairing
