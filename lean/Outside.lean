import Routes
import EightChain

/-! The open third pairing of the four-read block. Labels 25 to 30 model the
next six contacts (the idle X input or a fixed signal), 31 the return. Adapted from SmithOdd.SelectorJoint. -/
namespace SmithOdd.Fast
open Network Pairing ChordCore

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def port (i : ℕ) := [0,5,19,22,23,20,21,24,26,27,28,29,30,31][i]?.getD 0

def outside (a t x : Bool) :=
  let r := removeAt 0 thirdRow
  r ++ [(0,31)] ++ signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 25 a

def failed (t : Bool) (i : ℕ) := (if t then [1,3,4,6,7,10] else [3,4]).contains i

theorem failure (a t x : Bool) (h : (t && !x) = false) :
    Respects (outside a t x) (failed t) ∧ ∀ i < 14, failed t (port i) = false := by
  have hx : (outside a t x).all (fun e => failed t e.1 == failed t e.2) = true ∧
      ∀ i : Fin 14, failed t (port i) = false := by
    revert h
    cases a <;> cases t <;> cases x <;> decide +kernel
  exact ⟨fun e he => beq_iff_eq.mp (List.all_eq_true.mp hx.1 e he),fun i hi => hx.2 ⟨i,hi⟩⟩

def project (a : Bool) (i : ℕ) :=
  (if a then [0,4,1,6,6,1,6,6,6,4,4,1,2,3,4,2,5,4,2,2,5,6,3,4,7,7,8,9,10,11,12,13]
   else [0,2,1,6,6,1,6,6,6,2,2,1,5,3,4,5,5,2,2,2,5,6,3,4,7,7,8,9,10,11,12,13])[i]?.getD 0

theorem project_bound : ∀ (a : Bool) (i : Fin 32), project a i < 14 := by decide +kernel

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]

theorem extend_color (a : Bool) (f : Color ℕ) (h : Respects (exterior a) f) :
    Respects (outside a true false) (f ∘ project a) ∧
      ∀ i < 14, f (project a (port i)) = f i := by
  simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and]
  cases a
  · have ho : outside false true false = [(3,4),(16,20),(9,17),(10,1),(2,11),(8,21),(22,13),(14,23),(12,15),(6,7),(18,19),(24,25),(0,31),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(25,26),(27,28),(29,30)] := by decide +kernel
    have he : exterior false = [(0,13),(1,5),(2,6),(3,4),(7,8),(9,10),(11,12)] := by decide +kernel
    rw [he] at h
    rw [ho]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,Bool.false_eq_true,ite_false,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at *
    grind
  · have ho : outside true true false = [(3,4),(16,20),(9,17),(10,1),(2,11),(8,21),(22,13),(14,23),(12,15),(6,7),(18,19),(24,25),(0,31),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(13,16),(15,18),(17,14),(25,28),(27,30),(29,26)] := by decide +kernel
    have he : exterior true = [(0,13),(1,2),(3,5),(4,6),(7,10),(9,12),(11,8)] := by decide +kernel
    rw [he] at h
    rw [ho]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,ite_true,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at *
    grind


theorem restrict_color (a : Bool) (g : Color ℕ) :
    Respects (outside a true false) g ↔
      Respects (exterior a) (g ∘ port) ∧ ∀ i < 32, g i = g (port (project a i)) := by
  simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and]
  cases a
  · have ho : outside false true false = [(3,4),(16,20),(9,17),(10,1),(2,11),(8,21),(22,13),(14,23),(12,15),(6,7),(18,19),(24,25),(0,31),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(25,26),(27,28),(29,30)] := by decide +kernel
    have he : exterior false = [(0,13),(1,5),(2,6),(3,4),(7,8),(9,10),(11,12)] := by decide +kernel
    rw [ho,he]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,Bool.false_eq_true,ite_false,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    grind
  · have ho : outside true true false = [(3,4),(16,20),(9,17),(10,1),(2,11),(8,21),(22,13),(14,23),(12,15),(6,7),(18,19),(24,25),(0,31),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(13,16),(15,18),(17,14),(25,28),(27,30),(29,26)] := by decide +kernel
    have he : exterior true = [(0,13),(1,2),(3,5),(4,6),(7,10),(9,12),(11,8)] := by decide +kernel
    rw [ho,he]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,ite_true,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    grind


def writer (a t x : Bool) : Hub.Window :=
  ⟨32,port,Respects (outside a t x)⟩

theorem writer_ready (a t x : Bool) : (writer a t x).Ready 14 := by
  have hb : ∀ i : Fin 14, port i < 32 ∧
      (port i = 0 → i.val = 0) := by decide +kernel
  refine ⟨by change 0 < 32; decide,rfl,fun i hi => hb ⟨i,hi⟩,fun _ _ _ => rfl,?_⟩
  intro f g he hf
  have h : (ends (outside a t x)).all (fun i => decide (i < 32)) = true := by
    cases a <;> cases t <;> cases x <;> decide +kernel
  exact (respects_congr (E := outside a t x)
    (fun i hi => he i (of_decide_eq_true (List.all_eq_true.mp h i hi)))).mp hf

end SmithOdd.Fast

#print axioms SmithOdd.Fast.extend_color
#print axioms SmithOdd.Fast.restrict_color
#print axioms SmithOdd.Fast.writer_ready
