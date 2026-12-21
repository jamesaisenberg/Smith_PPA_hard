module
public import SmithOdd.SelectorInterval
public import SmithOdd.HubWord

/-! The selector's two caps and continuation survive D6 as actual
unbroken wires. The first lemma works for any protected pair. -/
@[expose] public section
namespace SmithOdd.SelectorBlock.Ownership
open Network Pairing Tape Function

variable {i j : ℕ}

theorem weave_keeps {a : ℕ → ℕ} {M : ℕ → Wiring} (loc : ℕ → ℕ) (m : ℕ)
    (b : ℕ → ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (hw : (i,j) ∈ M 0)
    (ha : ∀ k < m, i ≠ a k ∧ j ≠ a k) :
    (b i,b j) ∈ weave 0 a M loc m b := by
  induction m generalizing b with
  | zero =>
    rw [weave,rename]
    exact List.mem_map.mpr ⟨(i,j),hw,by simp [hi,hj]⟩
  | succ m ih =>
    rw [weave]
    apply List.mem_cons_of_mem
    obtain ⟨h₁,h₂⟩ := ha m (by omega)
    have h := ih (update b (a m) (loc (2*m+3))) (fun k hk => ha k (by omega))
    rwa [update_of_ne h₁,update_of_ne h₂] at h

/-- D6 never splits a wire with two nonpivot ends that no command addresses.
The conclusion concerns the actual list emitted before any splicing. -/
theorem ring_keeps {W cmds : Wiring} {first : Wire}
    (loc b : ℕ → ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (hw : (i,j) ∈ W)
    (hd : (ends W).Nodup)
    (ha : ∀ c ∈ first :: cmds, i ≠ c.1 ∧ j ≠ c.1) :
    (b i,b j) ∈ ringBody W first cmds loc b := by
  have hp : partner i W = j := partner_of_mem hd (.inl hw)
  have hq : partner j W = i := partner_of_mem hd (.inr hw)
  have hx : i ≠ partner 0 W ∧ j ≠ partner 0 W := by
    by_cases h0 : 0 ∈ ends W
    · have hz : partner (partner 0 W) W = 0 := by
        apply partner_of_mem hd
        exact (partner_mem h0).symm
      constructor
      · intro he; rw [← he,hp] at hz; exact hj hz
      · intro he; rw [← he,hq] at hz; exact hi hz
    · rw [(absent h0).2]; exact ⟨hi,hj⟩
  obtain ⟨h₁,h₂⟩ := ha first List.mem_cons_self
  have hw' : (i,j) ∈ stateAt (step W first) cmds 0 := by
    simp [stateAt,step,removeAt,hw,hi,Ne.symm hj,Ne.symm h₁,Ne.symm h₂,Ne.symm hi]
  have ht (k : ℕ) (hk : k < cmds.length) :
      i ≠ Pairing.target cmds k ∧ j ≠ Pairing.target cmds k := by
    simpa [Pairing.target,List.getElem?_eq_getElem hk] using
      ha cmds[k] (List.mem_cons_of_mem _ (List.getElem_mem hk))
  have hh := weave_keeps loc _ (update b (partner 0 W) (loc (2*cmds.length+3)))
    hi hj hw' ht
  rw [update_of_ne hx.1,update_of_ne hx.2] at hh
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)

def reserved : Wiring := [(30,31),(32,33),(34,35)]

def localCommands : Wiring :=
  before ++ [translate (2,3)] ++ inverse start after

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem untouched : ∀ r ∈ reserved, r ∈ start ∧
    ∀ c ∈ localCommands, c.1 ≠ r.1 ∧ c.1 ≠ r.2 ∧ c.2 ≠ r.1 ∧ c.2 ≠ r.2 := by
  have h : reserved.all (fun r => start.contains r && localCommands.all (fun c =>
      c.1 != r.1 && c.1 != r.2 && c.2 != r.1 && c.2 != r.2)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,
    and_assoc] using h

theorem local_keeps (p : ℕ) {c r : Wire}
    (hc : c ∈ rename (Interval.shift p) localCommands) (hr : r ∈ reserved) :
    Interval.shift p r.1 ≠ c.1 ∧ Interval.shift p r.2 ≠ c.1 := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have h := (untouched r hr).2 _ hd
  exact ⟨fun e => h.1 (Interval.inj p e.symm),fun e => h.2.1 (Interval.inj p e.symm)⟩


/-- The rest of a schedule need only avoid addressing the six interior
contacts. This includes both the visit framing and calls to other blocks. -/
theorem delegated {W cmds : Wiring} {first : Wire} (p : ℕ) (loc b : ℕ → ℕ)
    (hd : (ends W).Nodup)
    (hw : ∀ r ∈ reserved, (Interval.shift p r.1,Interval.shift p r.2) ∈ W)
    (h : ∀ c ∈ first :: cmds, c ∈ rename (Interval.shift p) localCommands ∨
       c.1 < p+30 ∨ p+35 < c.1) :
    ∀ r ∈ reserved, (b (Interval.shift p r.1),b (Interval.shift p r.2)) ∈
      ringBody W first cmds loc b := by
  intro r hr
  have hb : p+30 ≤ Interval.shift p r.1 ∧ Interval.shift p r.1 ≤ p+35 ∧
      p+30 ≤ Interval.shift p r.2 ∧ Interval.shift p r.2 ≤ p+35 := by
    simp only [reserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [Interval.shift]
  apply ring_keeps loc b (by omega) (by omega) (hw r hr) hd
  intro c hc
  rcases h c hc with hm|hm
  · exact local_keeps p hm hr
  · omega

end SmithOdd.SelectorBlock.Ownership
