module
public import SmithOdd.HubTargets
public import SmithOdd.Block

/-! Physical layout of the plan and of the child rings.
On a write, only the third operand can name the changed bit. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network Function

def Avoids (c : Block.Spec) (x : ℕ) :=
  (Block.ids c).1 ≠ x ∧ (Block.ids c).2.1 ≠ x ∧ (Block.ids c).2.2 ≠ x

def Writable (c : Block.Spec) (x : ℕ) :=
  (Block.ids c).1 ≠ x ∧ (Block.ids c).2.1 ≠ x ∧
  ((Block.ids c).2.2 = x → c.1 = Block.write ∧ (Block.signs c).2.2 = false)

structure Safe (A : Block.ArraySpec) (q : Event) (x : ℕ) : Prop where
  guard : ∀ j ∈ guards q, Avoids (A j) x
  active : Writable (A (main q)) x

structure ValidTargets (N : ℕ) (A : Block.ArraySpec) (Q : List Event) (t : Keys) : Prop where
  length : t.length = Q.length
  distinct : (hiddenIds t).Nodup
  listed : Listed N (Block.rows A) t
  used : ∀ x ∈ hiddenIds t, ∃ i < N, ¬ Avoids (A i) x
  safe : ∀ P q R, Q = P ++ q :: R → t.getD P.length 0 ≠ 0 → Safe A q (t.getD P.length 0)

abbrev GridPlan (N : ℕ) (A : Block.ArraySpec) (Q : List Event) :=
  Plan (width N) (initial N) (domain N) (Block.table A) address Q

structure Verified {N : ℕ} {A : Block.ArraySpec} {Q : List Event} (p : GridPlan N A Q)
    (t : Keys) : Prop extends ValidTargets N A Q t where
  correct : ∀ v : Setting, v 0 = false → ∀ q ∈ Q, Correct (Block.judgeAt A v) (Block.table A) q
  beginFalse : ∀ v : Setting, v 0 = false → ¬ listPass (Block.judgeAt A v) (Block.table A) p.first
  endFalse : ∀ v : Setting, v 0 = false → ¬ listPass (Block.judgeAt A v) (Block.table A) p.last

end SmithOdd.Pairing.Schedule.Grid
