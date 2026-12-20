module
public import SmithOdd.LeafOpening

/-! One complete dormant read, in cycle order. The four six-position
switches leave a single old wire incident to slot 3. Slots 24 through 29
are the read contacts, 30 is the dummy, 31 the cycle entry. -/
@[expose] public section
namespace SmithOdd.Hub.ReadCell
open Network Pairing

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def wires (rev : Bool) : Pairing.Wiring :=
  if rev then [(0,5),(1,26),(2,9),(4,19),(6,11),(7,24),(8,15),(10,27),(12,17),(13,28),(14,21),(16,25),(18,23),(20,30),(22,29)]
  else [(0,5),(1,25),(2,9),(4,19),(6,11),(7,27),(8,15),(10,24),(12,17),(13,29),(14,21),(16,26),(18,23),(20,30),(22,28)]

def pick (rev b : Bool) (i : ℕ) : ℕ :=
  (if rev then
    (if b then [31,26,26,30,30,31,31,24,24,26,26,31,31,28,28,24,24,31,31,30,30,28,28,31]
      else [26,26,30,30,26,26,24,24,30,30,24,24,25,25,30,30,25,25,26,26,30,30,26,26])
  else
    (if b then [31,24,24,30,30,31,31,26,26,24,24,31,31,28,28,26,26,31,31,30,30,28,28,31]
      else [25,25,30,30,25,25,24,24,30,30,24,24,26,26,30,30,26,26,25,25,30,30,25,25]))[i]?.getD 30

theorem bound : ∀ rev b (i : Fin 24), 24 ≤ pick rev b i ∧ pick rev b i ≤ 31 := by
  decide +kernel

theorem cover (rev : Bool) : (3 :: ends (wires rev)).Perm (List.range 31) := by
  cases rev <;> decide +kernel

theorem small {rev : Bool} {i : ℕ} (hi : i ∈ ends (wires rev)) : i < 31 :=
  List.mem_range.mp ((cover rev).mem_iff.mp (List.mem_cons_of_mem _ hi))

def sectionOK (m : ℕ → Bool) (g : Color ℕ) :=
  ∀ i < 23, m i = false → g i = g (i+1)

def internal (b : Bool) (g : Color ℕ) (last : Bool) :=
  sectionOK (Ring.alt b) g ∧ (b = true → last = g 0 ∧ g 23 = g 31)

private theorem nil (g : Color ℕ) : Respects [] g := by simp [Respects]

theorem passive (rev b : Bool) (g : Color ℕ) (last : Bool) :
    Respects (wires rev) g ∧ internal b g last ↔
      (b = true → last = g 31) ∧ g 3 = g 30 ∧ Respects (signal 24 (!b)) g ∧
      ∀ i < 24, g i = g (pick rev b i) := by
  cases rev <;> cases b <;>
    simp [wires,internal,sectionOK,Nat.forall_lt_succ_right,signal,respects_cons,nil,
      pick,Ring.alt] <;> grind

def mask (rev : Bool) (k : ℕ) :=
  (if rev then [2029944447,2021156380,2029944444,2130706431,2121918259,2130706239,1728049983,1719255091,1728037695,1627177740,1617952768,1626391308]
    else [1100881535,1092093468,1100881532,1201643519,1192855347,1201643327,1610612735,1601817843,1610600447,1509740492,1500515520,1508954060])[k/2]?.getD (0 : ℕ)

def paint (rev : Bool) (k i : ℕ) := (mask rev k).testBit i
def redirect (k : ℕ) (g : Color ℕ) (i : ℕ) := if i = k then false else g i

def port1 (rev : Bool) : ℕ := if rev then 29 else 24
def port2 (rev : Bool) : ℕ := if rev then 24 else 29

def certificate (rev : Bool) (k : ℕ) : Bool :=
  let g := paint rev k
  let h := redirect k g
  ((wires rev).all fun e => h e.1 == h e.2) &&
    ((List.range 23).all fun i => Ring.forced k i || g i == g (i+1)) &&
    (g 23 == h 3) && (g 30 == g (port1 rev)) && (!g (port2 rev)) &&
    (g 25 == g 26) && (g 27 == g 28) && ((List.range 31).any fun i => g i)

theorem verified : ∀ rev (k : Fin 24), k.val % 2 = 1 → certificate rev k = true := by
  decide +kernel

theorem active (rev : Bool) {k : ℕ} (hl : k < 24) (ho : k%2 = 1) :
    let g := paint rev k
    let h := redirect k g
    Respects (wires rev) h ∧ sectionOK (Ring.forced k) g ∧ g 23 = h 3 ∧
    g 30 = g (port1 rev) ∧ g (port2 rev) = false ∧ g 25 = g 26 ∧ g 27 = g 28 ∧
    ∃ i < 31, g i = true := by
  have hc := verified rev ⟨k,hl⟩ ho
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,he⟩,h1⟩,h2⟩,h3⟩,h4⟩,i,hi,ht⟩ := hc
  exact ⟨hw,fun j hj hm => (hs j hj).resolve_left (by simp [hm]),he,h1,h2,h3,h4,i,hi,ht⟩

end SmithOdd.Hub.ReadCell
