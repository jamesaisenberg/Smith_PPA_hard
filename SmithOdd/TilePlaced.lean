module
public import SmithOdd.TileLabels

/-! Open contacts of a block after placement. -/
@[expose] public section
namespace SmithOdd.Pairing.Tile
open Network Tape Schedule

variable {a x : ℕ} {s : Signs} {U Z : Wiring}

def blank1 (a : ℕ) (y z : Bool) := rename (offset a) (open1 y z)
def blank2 (a : ℕ) (x z : Bool) := rename (offset a) (open2 x z)
def blank3 (a : ℕ) (x y : Bool) := rename (offset a) (open3 x y)

theorem dormant (hx : 0 < x) (h : Dormant 24 x pairs Z) (a : ℕ) (s : Signs) :
    Dormant (a+24) (a+x) (rename (label a s) pairs) (rename (offset a) Z) := by
  intro g hu hz
  rw [perm_iff (base_perm a s),rename_respects] at hu
  rw [rename_respects] at hz
  simpa [offset,hx.ne',Nat.add_assoc] using h _ hu hz

theorem first_at (a : ℕ) (s : Signs) (y z : Bool) :
    Dormant (a+24) (a+1) (rename (label a s) pairs) (blank1 a y z) :=
  dormant (by decide : 0 < 1) (first y z) _ _

theorem second_at (a : ℕ) (s : Signs) (x z : Bool) :
    Dormant (a+24) (a+7) (rename (label a s) pairs) (blank2 a x z) :=
  dormant (by decide : 0 < 7) (second x z) _ _

theorem third_at (a : ℕ) (s : Signs) (x y : Bool) :
    Dormant (a+24) (a+15) (rename (label a s) pairs) (blank3 a x y) :=
  dormant (by decide : 0 < 15) (last x y) _ _

theorem open_perm (a : ℕ) (s : Signs) (x y : Bool) :
    (rename (label a s) (open3 (x ^^ s.1) (y ^^ s.2.1))).Perm (blank3 a x y) := by
  rw [translate,blank3]
  apply List.Perm.map
  obtain ⟨h1,h2,_,hp⟩ := signal_flip s x y false
  simp only [open3,rename_append,hp]
  exact (h1.append h2).append_right _

theorem cross_rename (a : ℕ) (s : Signs) (u : ℕ) (g : Color ℕ) (q : Bool) :
    crossed 0 (label a s u) g q ∘ label a s = crossed 0 u (g ∘ label a s) q := by
  funext i
  have h : label a s i = 0 ↔ i = 0 := by
    calc
      _ ↔ label a s i = label a s 0 := by rw [zero]
      _ ↔ _ := (inj a s).eq_iff
  simp only [crossed,Function.comp_apply,Function.update_apply,h,(inj a s).eq_iff]

theorem active_labels (a : ℕ) (s : Signs) (h : s.2.2 = false) {k : ℕ} (_hk : k < 6) :
    label a s (15+k) = a+15+k := by
  simp only [label,offset,flip,h]
  split_ifs <;> grind

theorem special_at (a : ℕ) (s : Signs) (h : s.2.2 = false) (b x y : Bool) :
    Special a (a+24) (link (put a s write) b).1 (a+15) (side (put a s write) b)
      (blank3 a x y) := by
  rw [put,relocate_link (inj a s) (zero a s),relocate_side (inj a s) (zero a s)]
  simp only [Special,Anchored,← perm_iff (open_perm a s x y),rename_respects,cross_rename]
  intro ha g q hw hz
  have hl := special b (x ^^ s.1) (y ^^ s.2.1)
  have hc : Anchored 0 24 (link write b).1 15 (side write b)
      (open3 (x ^^ s.1) (y ^^ s.2.1)) := by
    intro f hu hd he hm i hi hi'
    have hb : f ∘ back a s ∘ label a s = f := by funext u; simp
    have h1 : (f ∘ back a s) ∘ label a s = f := hb
    have hv := ha (f ∘ back a s) (by rw [h1]; exact hu) (by rw [h1]; exact hd)
      (by rw [← ends_at a s,Function.comp_apply,back_label]; exact he)
      (fun k hk => by rw [← active_labels a s h hk,Function.comp_apply,back_label]; exact hm k hk)
    have hi0 := (inside (a := a) (s := s)).mpr (show Inside 0 24 i from ⟨hi,hi'⟩)
    simpa using hv _ hi0.1 hi0.2
  have he := hl hc _ _ hw hz
  have h0 : label a s 15 = a+15 := active_labels a s h (k := 0) (by decide)
  simpa only [Function.comp_apply,ends_at,h0,active_labels a s h (show 5 < 6 by decide),
    active_labels a s h (show 1 < 6 by decide),active_labels a s h (show 2 < 6 by decide),
    active_labels a s h (show 3 < 6 by decide),active_labels a s h (show 4 < 6 by decide)] using he

end SmithOdd.Pairing.Tile
