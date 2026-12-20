module
public import SmithOdd.LeafBoundary
public import SmithOdd.LeafExterior

/-! Global composition from local scheduling, boundary semantics, and
the behavior of a chorded child at its terminals. First obtain an accepted
initial coloring test without using active rejection. Only then invoke
the suppression and active-row theorems. -/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM Hub Pairing.Schedule Payload

structure Construction (z : Known) where
  n : ℕ
  initialPairs : Pairing.Wiring
  domain : ℕ → Prop
  routes : Table
  addresses : Address
  events : List Pairing.Schedule.Event
  schedule : Pairing.Schedule.Plan n initialPairs domain routes addresses events
  memory : Memory
  bank : (ℕ → Bool) → Bank
  check : Pairing.Schedule.Event
  slot : ℕ
  only : UniqueExit events addresses routes memory slot check
  trace : CircuitCode
  ring : ChordRing
  site : Site memory.scheme ring
  room : ∀ v : Name, v.length = z.val.1 → (word trace v).length < site.shape.children.length
  regular : ∀ b, Regular site.y schedule memory b (bank b)
  boundaries : ∀ b, Boundaries z.val site.shape.children trace b
    (judge addresses (bank b)) routes check
  response : ResponseSpec ring
  passive : site.Matches response
  active : site.Covered

namespace Construction
variable {z : Known} (G : Construction z)

theorem width : z.val.1 < G.site.shape.children.length := by
  have h := G.room _ (length_zeroVertex z.val.1)
  simp only [word,key,List.length_cons,List.length_append,length_zeroVertex] at h
  omega

theorem available : G.slot < G.site.raw.B.size 0 ∧ G.slot % 2 = 1 ∧
    G.slot ∉ G.site.raw.B.children := by
  have hm : G.slot ∈ marks G.addresses G.routes G.events := by
    obtain ⟨P,R,hq,hk⟩ := G.only.atSlot
    exact marks_mem.mpr ⟨P,G.check,R,hq,hk⟩
  obtain ⟨i,hi,hpos⟩ := G.schedule.hidden hm
  have hf := G.site.assembly.frame
  have hn : (0 : ℕ) ≠ G.site.y := (G.site.raw.B.child_ne G.site.child).symm
  rw [← hf.size _ G.memory.scheme.shape.board.root hn,← hf.ids]
  refine ⟨?_,by omega,G.only.free⟩
  change G.slot < (G.memory.word 0).size
  rw [G.memory.root_word,(G.regular (fun _ => false)).root,hpos,Word.size,Pairing.ringSize]
  omega

theorem off (d : Move) (b : ℕ → Bool) (hd : d.Valid G.site.raw.B) (hn : d.ring ≠ G.site.y) :
    G.site.raw.Accept d b ↔ d = exitAt G.slot ∧
      ∃ u, u.length = z.val.1 ∧ oddAt z.val u = true ∧
        Stores G.site.shape.children b (word G.trace u) := by
  rw [(G.regular b).replaced G.site.assembly G.only (G.site.compatible G.response G.passive)
    hd hn,(G.boundaries b).change G.room]
  rfl

theorem start :
    G.site.raw.Accept (exitAt G.slot)
      (flags G.site.shape.children (word G.trace (zeroVertex z.val.1))) := by
  have hd : (exitAt G.slot).Valid G.site.raw.B :=
    ⟨⟨G.site.raw.B.root,G.available.1,fun _ => rfl,fun _ => G.available.2.2⟩,.inr G.available.2.1⟩
  exact (G.off _ _ hd (G.site.raw.B.child_ne G.site.child).symm).mpr
    ⟨rfl,_,length_zeroVertex _,z.property,fun _ hi => nth_flag G.site.shape.nodup _ hi⟩

variable (F : ∀ z : Known, Construction z)

def compiler : RawCompiler where
  raw z := (F z).site.raw
  trace z := (F z).trace
  k z := (F z).site.y
  l z := (F z).ring.l
  slot z := (F z).slot
  room z := (F z).width
  child z := (F z).site.child
  chord z := (F z).site.len.symm ▸ (F z).ring.parity
  wire z := (F z).site.wire
  publicSlot z := (F z).available

theorem correct : (compiler F).Correct where
  ordinary z d b hd hl hr := by
    by_cases hy : d.ring = (F z).site.y
    · refine iff_of_false ((F z).site.ordinary (F z).start (F z).active hd hy hl hr b) ?_
      rintro ⟨rfl,_⟩
      exact (F z).site.raw.B.child_ne (F z).site.child hy.symm
    · exact (F z).off d b hd hy
  exceptional z _ hj b := (F z).site.extra (F z).start (F z).active hj b

theorem reduction (h : (compiler F).Poly) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  RawCompiler.reduction (correct F) h

theorem hardness (h : (compiler F).Poly) : PPAHardnessGoal :=
  RawCompiler.hardness (correct F) h

end Construction
end SmithOdd.Undirected
