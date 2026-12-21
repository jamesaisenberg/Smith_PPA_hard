module
public import SmithOdd.HubNetCode

/-! Reading signs back recovers the evaluator's wire values.
The equation invariant holds in both directions at every prefix. -/
@[expose] public section

namespace SmithOdd.Pairing.Net.Code

open Block Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

variable {n o i j : ℕ} {G : RawList} {g : Raw} {v : Schedule.Setting}

def Agree (v : Schedule.Setting) (o n : ℕ) (G : RawList) :=
  bits v (o+n) G.length = extend n G (bits v o n)

theorem Agree.at_gate (h : Agree v o n G) (hi : i < G.length) :
    v (o+n+1+i) = ((run (bits v o n) G).getD (n+i) false ^^ sign (G.getD i empty).1) := by
  have hv := congrArg (fun L => L.getD i false) h
  simpa [bits,window,extend,List.getD_eq_getElem?_getD,hi] using hv

theorem Agree.wire (h : Agree v o n G) (hz : v 0 = false) (j : ℕ) :
    Block.read v (Code.wire o n G j) = (run (bits v o n) G).getD j false := by
  unfold Code.wire
  by_cases hj : j < n+G.length
  · rw [ite_eq_left hj,Block.read]
    by_cases hi : j < n
    · obtain ⟨L,hL⟩ := prefix_evalCode interpretation false (bits v o n) G
      have hl : j < (bits v o n).length := by simpa using hi
      rw [run,← hL,List.getD_eq_getElem?_getD,List.getElem?_append_left hl]
      simp [signAt,hi,bits,window]
    have hn : n ≤ j := by omega
    have hg := h.at_gate (i := j-n) (by omega)
    rw [show n+(j-n) = j by omega,show o+n+1+(j-n) = o+1+j by omega] at hg
    simp [signAt,hi,hg]
  · simp [hj,Block.read,hz,List.getD_eq_getElem?_getD]

theorem Agree.arg (h : Agree v o n G) (hz : v 0 = false) (g : Raw) (i : ℕ) :
    Block.read v (Code.arg o n G g i) =
      g.2[i]?.elim false ((run (bits v o n) G).getD · false) := by
  rw [Code.arg,h.wire hz,List.getD_eq_getElem?_getD (l := g.2)]
  cases g.2[i]? with
  | none =>
    simp [List.getD_eq_getElem?_getD]
  | some _ => rfl

theorem pair_eval (hz : v 0 = false) (op : Op) (x y : Lit) :
    (Block.read v (pair op x y).1 && Block.read v (pair op x y).2) =
      ((match op with
      | .const b => b
      | .not => !(Block.read v x)
      | .and => Block.read v x && Block.read v y
      | .or => Block.read v x || Block.read v y) ^^ sign op) := by
  cases op <;> simp [Block.read,pair,neg,sign,hz]

theorem Agree.one (h : Agree v o n G) (hz : v 0 = false) (g : Raw) :
    (Block.read v (Code.one o n G g).2.1 && Block.read v (Code.one o n G g).2.2) =
      (result (run (bits v o n) G) g ^^ sign g.1) := by
  unfold Code.one
  rw [pair_eval hz,h.arg hz,h.arg hz]
  obtain ⟨op,args⟩ := g
  cases op <;> rfl

theorem agree_append (v : Schedule.Setting) (o n : ℕ) (G : RawList) (g : Raw) :
    Agree v o n (G ++ [g]) ↔ Agree v o n G ∧
      v (o+n+1+G.length) = (result (run (bits v o n) G) g ^^ sign g.1) := by
  have he : bits v (o+n) (G ++ [g]).length = bits v (o+n) G.length ++ [v (o+n+1+G.length)] := by
    rw [List.length_append,List.length_singleton,bits,window,← List.range'_append_1,List.map_append]
    rfl
  rw [Agree,he,extend_append (length_bits v o n)]
  constructor
  · intro h
    have hh := List.append_inj h (by simp)
    exact ⟨hh.1,(List.singleton_inj.mp hh.2)⟩
  · rintro ⟨h1,h2⟩
    rw [h2,show bits _ _ _ = _ from h1]

theorem holds_iff (hz : v 0 = false) (o n : ℕ) (G : RawList) :
    Holds v (gates o n G) ↔ Agree v o n G := by
  induction G using List.reverseRecOn with
  | nil => simp [Holds,gates,Agree,bits,window,extend]
  | append_singleton G g ih =>
    have he : Holds v (gates o n (G ++ [g])) ↔ Holds v (gates o n G) ∧
        v (one o n G g).1 = (Block.read v (one o n G g).2.1 && Block.read v (one o n G g).2.2) := by
      simp [Holds,gates_append,or_imp,forall_and]
    rw [he,ih,agree_append]
    exact and_congr_right fun h => by rw [h.one hz]; rfl

theorem realizes (n : ℕ) (C : CircuitCode) :
    Realizes n C.1.length (evalCircuitOutputs C) (compile n C) (extend n C.1) where
  length _ _ := length_extend _ _ _
  targets o := targets o n C.1
  ordered o := ordered o n C.1
  bounded o l hl := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact wire_bound _ _ _ _
  exact o _ hz := holds_iff hz o n C.1
  output o v hz hv := by
    have h := (holds_iff hz o n C.1).mp hv
    simp only [compile,List.map_map,evalCircuitOutputs,evalOutputs]
    exact List.map_congr_left fun i _ => h.wire hz i

end SmithOdd.Pairing.Net.Code
