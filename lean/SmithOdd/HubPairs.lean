module
public import SmithOdd.HubShape
public import SmithOdd.HubExterior
public import SmithOdd.SplicePoly

/-! Compile a list of paired free legs, allowing either orientation. -/
@[expose] public section

namespace SmithOdd.Hub.Pairs

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Network

variable {E : Wires ℕ} {B : Board}

/-- Exactly one incidence per free label. -/
structure Covers (B : Board) (E : Wires ℕ) : Prop where
  nodup : (ends E).Nodup
  mem : ∀ x, x ∈ ends E ↔ x ∈ B.free

theorem covers_of_perm {S : Shape} (h : (ends E).Perm S.board.free) :
    Covers S.board E := ⟨h.nodup_iff.mpr S.free_nd,fun _ => h.mem_iff⟩

def mate (E : Wires ℕ) (x : ℕ) := Pairing.partner x E

theorem mate_poly : ComputableInPolyTime (fun p : Wires ℕ × ℕ => mate p.1 p.2)
    (encProd encEdgeList encNat) encNat := Pairing.partner_poly (.snd _ _) (.fst _ _)

def paired (h : Covers B E) : Paired where
  B := B
  mate := mate E
  closed _ hx := (h.mem _).mp (Pairing.endpoints (Pairing.partner_mem ((h.mem _).mpr hx))).2
  distinct x hx := by
    intro he
    have hp := Pairing.partner_mem ((h.mem _).mpr hx)
    change Pairing.partner x E = x at he
    rw [he] at hp
    have hn := (List.nodup_flatMap.mp h.nodup).1 _ (hp.elim id id)
    exact (List.nodup_cons.mp hn).1 List.mem_cons_self
  inverse _ hx := Pairing.partner_inv h.nodup ((h.mem _).mpr hx)

theorem respects_iff (h : Covers B E) (f : ℕ → Bool) :
    Network.Respects E f ↔ ∀ x ∈ B.free, f x = f ((paired h).mate x) := by
  constructor
  · intro hr x hx
    rcases Pairing.partner_mem ((h.mem _).mpr hx) with hm|hm
    · exact hr _ hm
    · exact (hr _ hm).symm
  · rintro hf ⟨x,y⟩ hxy
    have he : (paired h).mate x = y := Pairing.partner_of_mem h.nodup (Or.inl hxy)
    exact (hf x ((h.mem _).mp (Pairing.endpoints (Or.inl hxy)).1)).trans (congrArg f he)

end SmithOdd.Hub.Pairs
