module

public import SmithOdd.LeafRegular
public import SmithOdd.MixedKeep
public import SmithOdd.ReadGlobal

@[expose] public section

/-! The selector itself is the last read of y in spatial order.
Starting with this read, take the others in decreasing order. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Hub

theorem reverse_order (n : ℕ) : ReadChain.Order (fun j => n-j) n (n+1) := by
  have he : n :: (List.range n).map (fun i => n-(i+1)) =
      (List.range (n+1)).map (fun i => n-i) := by
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]; rfl
  rw [ReadChain.Order,Nat.sub_zero,he]
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro j
    simp only [List.mem_map,List.mem_range]
    exact ⟨by rintro ⟨i,hi,rfl⟩; omega,fun h => ⟨n-j,by omega,by omega⟩⟩
  apply List.Nodup.map_on _ List.nodup_range
  simp only [List.mem_range]; intros; omega

variable (M : Books) (z : Known)

def reads := Grid.occ (N M z) (physicalRows M z) (Y M z)
def offsetY := Grid.left (N M z)
def dirs := List.replicate (reads M z).length true
def order (i : ℕ) := (reads M z).length - i

theorem input_ne :
    (physicalInputs M z).t ≠ Y M z ∧ (physicalInputs M z).x ≠ Y M z ∧
    (physicalInputs M z).a ≠ Y M z := by
  have hu : y M z ∈ vars (program M z) := by
    rw [program_vars,← totalR]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hn (i : ℕ) (h : y M z ≠ i) : wire M z i ≠ Y M z :=
    fun he => h ((allocation M z).eq_of_key hu he.symm)
  simp only [physicalInputs]
  exact ⟨hn _ (by unfold y spanL T; omega),hn _ (by unfold y x; omega),hn _ (by unfold y A spanL; omega)⟩

private theorem only_y (p : ℕ) (I : MixedGrid.Inputs) (k : ℕ)
    (ht : I.t ≠ k) (hx : I.x ≠ k) (ha : I.a ≠ k) (hy : I.y = k) :
    Grid.indices (MixedGrid.more p I) k = [p+21] := by
  simp [Grid.indices,MixedGrid.more,ht,hx,ha,hy]

theorem reads_eq : (memory M z).occ (Y M z) = reads M z ++ [offsetY M z + 21] := by
  obtain ⟨ht,hx,ha⟩ := input_ne M z
  have hh : (physicalInputs M z).y = Y M z := by simp only [physicalInputs]
  have he := only_y (Grid.left (N M z)) _ _ ht hx ha hh
  unfold reads offsetY
  exact (congrFun (assigned M z).occ (Y M z)).trans
    ((MixedGrid.occ_eq (N M z) (physicalRows M z) (physicalInputs M z) (Y M z)).trans
      (congrArg (List.append (Grid.occ (N M z) (physicalRows M z) (Y M z))) he))

def readPlan : ReadPlan (memory M z) where
  y := Y M z
  earlier := earlier M z
  last := children_last M z
  offset := offsetY M z
  dirs := dirs M z
  order := order M z
  complete := by
    rw [reads_eq,dirs,List.length_replicate,List.length_append]
    exact reverse_order _
  held := MixedGrid.held (layoutPlan M z)

theorem special_read :
    (memory M z).atIndex (Y M z) (order M z 0) = offsetY M z + 21 := by
  simp [Memory.atIndex,reads_eq,order,List.getD_eq_getElem?_getD]

theorem extra_read (j : ℕ) (hj : j < (reads M z).length) :
    (memory M z).atIndex (Y M z) (order M z (j+1)) =
      (reads M z)[(reads M z).length-(j+1)]'(by omega) := by
  have hi : (reads M z).length-(j+1) < (reads M z).length := by omega
  simp [Memory.atIndex,reads_eq,order,List.getD_eq_getElem?_getD,hi]

end SmithOdd.Undirected.Book
