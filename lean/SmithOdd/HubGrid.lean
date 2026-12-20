module
public import SmithOdd.HubMachine
public import SmithOdd.Tile

/-! Physical layout of an arbitrary array of 24-contact tiles.
Consecutive pairs supply the resting matching, including the external
spacers at the two ends. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network Tape Function

def width (N : ℕ) := 4 + 24*N
def domain (N i : ℕ) := i < N
def left (i : ℕ) := 2 + 24*i
def address (i : ℕ) : Wire := (left i,left i+24)
def shift (a x : ℕ) := if x = 0 then 0 else a+x
def consecutive (m : ℕ) : Wiring := (List.range m).map fun i => (2*i,2*i+1)
def initial (N : ℕ) := consecutive (2+12*N)
def pad (a : ℕ) : Wiring := [(a+13,a+14),(a+21,a+22),(a+23,a+24)]
def ports (a : ℕ) (x y z : Bool) :=
  signal (a+1) x ++ signal (a+7) y ++ signal (a+15) z ++ pad a

abbrev Triple := ℕ × ℕ × ℕ
abbrev Rows := ℕ → Triple

def data (r : Rows) (v : Setting) (i : ℕ) :=
  ports (left i) (v (r i).1) (v (r i).2.1) (v (r i).2.2)

variable {N m i j x : ℕ} {T : Table} {U : Wiring} {d : Bank}

theorem shift_inj (a : ℕ) : Function.Injective (shift a) := by
  intro i j h
  unfold shift at h
  split_ifs at h <;> omega

theorem ends_consecutive (m : ℕ) : ends (consecutive m) = List.range (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show consecutive (m+1) = consecutive m ++ [(2*m,2*m+1)] from by
      simp [consecutive,List.range_succ],ends_append,ih,show 2*(m+1) = 2*m+1+1 by omega,
      List.range_succ,List.range_succ,List.append_assoc]
    rfl

theorem initial_matches (N : ℕ) : Matches (width N) (initial N) := by
  unfold initial Matches width
  rw [ends_consecutive,show 2*(2+12*N) = 4+24*N by omega]

theorem present (h : i < m) : (2*i,2*i+1) ∈ consecutive m :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

theorem head (N : ℕ) : partner 0 (initial N) = 1 :=
  partner_of_mem (initial_matches N).nodup (.inl (present (i := 0) (by omega : 0 < 2+12*N)))

theorem bounds (h : i < N) : 2 ≤ left i ∧ left i+24 < width N := by
  unfold left width
  omega

theorem raw_region (h : i < N) :
    Region (width N) (left i) (left i+24) (rename (shift (left i)) Tile.pairs) := by
  have hs : Sparse Tile.pairs := ⟨Tile.base_matches.nodup,List.mem_cons_self⟩
  have ha := bounds h
  have hm (x : ℕ) : x ∈ ends (rename (shift (left i)) Tile.pairs) ↔
      x = 0 ∨ left i < x ∧ x < left i + 24 := by
    rw [rename_ends,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hh := Tile.base_matches.mem.mp hy
      unfold shift; split <;> omega
    · rintro (rfl|⟨hx,hx'⟩)
      · exact ⟨0,hs.zero,rfl⟩
      exact ⟨x-left i,Tile.base_matches.mem.mpr (by omega),by unfold shift; split <;> omega⟩
  refine ⟨hs.rename_of (shift_inj _) rfl,by omega,by omega,ha.2,by omega,?_,?_,?_,hm⟩ <;>
    rw [hm] <;> omega

theorem raw_stores (h : i < N) :
    Stores (initial N) (left i) (rename (shift (left i)) Tile.pairs) := by
  have he (k : ℕ) : localName (left i) (shift (left i) k) = left i+k := by
    unfold localName shift
    split_ifs <;> omega
  intro x hx
  obtain ⟨e,he'⟩ : ∃ e ∈ rename (shift (left i)) Tile.pairs,
      e = (x,partner x (rename (shift (left i)) Tile.pairs)) ∨
      e = (partner x (rename (shift (left i)) Tile.pairs),x) := by
    rcases partner_mem hx with hm|hm
    · exact ⟨_,hm,.inl rfl⟩
    · exact ⟨_,hm,.inr rfl⟩
  obtain ⟨he',hor⟩ := he'
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he'
  obtain ⟨k,hk,heq⟩ := List.mem_map.mp hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hlen := List.mem_range.mp hk
  have hmem : (localName (left i) (shift (left i) (2*k)),
      localName (left i) (shift (left i) (2*k+1))) ∈ initial N := by
    rw [he,he]
    have hn := present (by omega : 1+12*i+k < 2+12*N)
    unfold left initial
    convert hn using 1
    congr 1 <;> omega
  apply partner_of_mem (initial_matches N).nodup
  rcases hor with hx|hx <;> obtain ⟨h1,h2⟩ := Prod.mk.inj hx
  · rw [← h2,← h1]; exact .inl hmem
  · rw [← h1,← h2]; exact .inr hmem

def Starts (N : ℕ) (T : Table) := ∀ i < N, Sparse (base (T i)) ∧
  SameMates (rename (shift (left i)) Tile.pairs) (base (T i))

theorem Starts.region (h : Starts N T) (hi : i < N) :
    Region (width N) (left i) (left i+24) (base (T i)) :=
  (raw_region hi).move (h i hi).1 ((h i hi).2.ends_perm (raw_region hi).sparse (h i hi).1)

theorem ready (h : Starts N T) : Ready (width N) (domain N) address (rest T) (initial N) := by
  refine ⟨initial_matches N,head N,fun i hi => h.region hi,?_,?_⟩
  · intro i hi
    exact (raw_stores hi).replace (h i hi).2
      ((h i hi).2.ends_perm (raw_region hi).sparse (h i hi).1) (fun _ _ => rfl)
  · intro i j hi hj hij x h1 h2
    have hh := (h.region hi).occupy.mp h1
    have hh' := (h.region hj).occupy.mp h2
    unfold left at hh hh'
    omega

theorem signal_ends (x : ℕ) (b : Bool) :
    (ends (signal x b)).Perm (List.range' x 6) := by
  cases b
  · rfl
  · change [x,x+3,x+2,x+5,x+4,x+1].Perm [x,x+1,x+2,x+3,x+4,x+5]
    exact .cons _ ((List.perm_append_comm (l₁ := [x+3,x+2,x+5,x+4]) (l₂ := [x+1])).trans
      (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.cons _ (List.Perm.swap _ _ _))))))

theorem ports_ends (a : ℕ) (x y z : Bool) :
    (ends (ports a x y z)).Perm (List.range' (a+1) 24) := by
  rw [ports,ends_append,ends_append,ends_append]
  apply (List.Perm.append (((signal_ends _ _).append (signal_ends _ _)).append (signal_ends _ _))
    (.refl _)).trans
  have hp : ends (pad a) = [a+13,a+14] ++ [a+21,a+22,a+23,a+24] := rfl
  rw [hp,List.append_assoc _ (List.range' _ 6),← List.append_assoc (List.range' (a+15) 6)]
  exact List.Perm.append_left _ ((List.perm_append_comm (l₁ := List.range' (a+15) 6)
    (l₂ := [a+13,a+14])).append_right [a+21,a+22,a+23,a+24])

theorem span24 (a : ℕ) :
    (List.range' (a+1) 24).Perm ((a+24) :: labels a (a+24)) := by
  apply (List.perm_ext_iff_of_nodup List.nodup_range' _).mpr
  · intro x
    simp only [List.mem_range',List.mem_cons,mem_labels,Inside]
    exact ⟨by rintro ⟨_,_,_⟩; omega,fun _ => ⟨x-(a+1),by omega,by omega⟩⟩
  · exact List.nodup_cons.mpr ⟨by simp [Inside],List.nodup_range.filter _⟩

theorem line_of_ends (N : ℕ)
    (h : ∀ i < N, (ends (d i)).Perm (List.range' (left i+1) 24)) :
    Line (width N) (domain N) address d := by
  refine ⟨by unfold width; omega,?_,?_,?_,?_,?_,fun i hi => (h i hi).trans (span24 _)⟩
  · intro i hi; simp only [domain,address,left,width] at *; omega
  · intro x hx hn
    refine ⟨(x-2)/24,?_⟩
    simp only [domain,address,left,width] at *
    omega
  · intro i hi
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,by unfold domain at *; omega,by simp [address,left]; omega⟩
  · cases N with
    | zero => exact .inl rfl
    | succ N => exact .inr ⟨N,Nat.lt_succ_self N,by simp [address,left,width]; omega⟩
  · intro i j _ _ hne; simp only [address,left]; omega

theorem line (N : ℕ) (r : Rows) (v : Setting) :
    Line (width N) (domain N) address (data r v) :=
  line_of_ends N (fun _ _ => ports_ends _ _ _ _)

end SmithOdd.Pairing.Schedule.Grid
