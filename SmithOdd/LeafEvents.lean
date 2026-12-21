module
public import SmithOdd.LeafReplace
public import SmithOdd.HubOutcome

/-! Root and ordinary child exits after changing one physical ring.
The reference word at y is only used passively. In particular we never
require its reads to be oriented at its own marker. -/
@[expose] public section
namespace SmithOdd.Pairing.Schedule
open Network
variable {D : ℕ → Prop} {n i : ℕ} {W E : Wiring} {B : Address} {T : Table}
  {Q P R : List Event} {t : Event} {d : Bank} {M : Hub.Memory}
  {b : ℕ → Bool} {m : Hub.Move}

structure Regular (y : ℕ) (p : Plan n W D T B Q) (M : Hub.Memory) (b : ℕ → Bool) (d : Bank) : Prop where
  root : M.root = p.root
  line : Line n D B d
  sound : Sound D T (judge B d)
  correct : ∀ q ∈ Q, Correct (judge B d) T q
  external : Supplies n D d (M.external b)
  beginFalse : ¬ listPass (judge B d) T p.first
  endFalse : ¬ listPass (judge B d) T p.last
  children : ∀ i ∈ M.children, i ≠ y → ∃ P t R, Q = P ++ t :: R ∧
    i = marker B (beforeJobs T P t) ∧
    Placed M i b n D B (middle T t (rev t)) (main t) (distinguished T t).1

variable {y : ℕ} {p : Plan n W D T B Q}

theorem Regular.flat (h : Regular y p M b d) (hi : i ∈ M.children) (hn : i ≠ y) :
    M.Oriented i b := by
  obtain ⟨P,t,R,rfl,rfl,hp⟩ := h.children _ hi hn
  exact p.oriented h.root h.line hp

theorem Regular.no_idle (h : Regular y p M b d) :
    ¬ M.scheme.build.Accept ⟨0,0⟩ b := by
  rw [M.scheme.idle_pass,M.root_iff (by rfl),show M.scheme.word 0 = M.root from M.root_word,
    h.root,Plan.root,p.closes.row,show p.closes.word.n = n from rfl,accepts_iff h.external]
  cases hb : b 0 with
  | true =>
    rw [show p.closes.word.endIndex true = 0 from rfl,stateAt,List.take_zero,List.foldl_nil,
      h.line.rest p.start,h.sound.holds p.prepared]
    exact h.beginFalse
  | false =>
    have ht := (p.coherent.valid.run p.start).2
    have he : (code W B T p.first Q).length ≤ p.closes.word.endIndex false := by
      rw [p.closes.length]
      simp [Hub.Word.endIndex]
    rw [stateAt,List.take_of_length_le he]
    exact fun ha => h.endFalse ((h.sound.holds (p.coherent.final p.nonempty)).mp
      ((h.line.rest ht).mp ha))

theorem Regular.root_exit (h : Regular y p M b d) (hm : m.Valid M.scheme.shape.board)
    (hr : m.ring = 0) (hs : m.slot % 2 = 1) :
    M.scheme.build.Accept m b ↔ publicMove B T Q (judge B d) m := by
  have he : m.slot = 2*(m.slot/2)+1 := by omega
  rw [M.scheme.exit hm he,M.root_iff hr,M.root_iff hr,h.root,
    show p.root.n = n from rfl,p.classify_passes h.line h.sound h.correct h.external,
    publicMove,and_iff_right hr]
  unfold atMarker
  rw [← he]

theorem Regular.classify (h : Regular y p M b d) (hne : m.ring ≠ y)
    (hm : m.Valid M.scheme.shape.board) :
    M.scheme.build.Accept m b ↔ publicMove B T Q (judge B d) m := by
  rcases M.scheme.shape.board.mem_rings.mp hm.1.1 with hr|hc
  · rcases hm.2 with hs|hs
    · have he : m = ⟨0,0⟩ := by cases m; simp_all
      subst m
      refine iff_of_false h.no_idle ?_
      rintro ⟨_,P,t,R,_,he,_⟩
      change 0 = _ at he
      unfold marker at he
      omega
    · exact h.root_exit hm hr hs
  · have hn := M.scheme.child_ne hc
    exact iff_of_false (M.no_child hm hc (h.flat hc hne)) (fun he => hn he.1)


/-- Hide all the markers except a specified occurrence. -/
structure UniqueExit (Q : List Event) (B : Address) (T : Table) (M : Hub.Memory)
    (slot : ℕ) (t : Event) : Prop where
  atSlot : ∃ P R, Q = P ++ t :: R ∧ slot = marker B (beforeJobs T P t)
  free : slot ∉ M.children
  only : ∀ i ∈ marks B T Q, i ∉ M.children → i = slot

variable {slot : ℕ}

theorem UniqueExit.iff_change (h : UniqueExit Q B T M slot t)
    (hm : m.Valid M.scheme.shape.board) (F : Judge) :
    publicMove B T Q F m ↔ m = ⟨0,slot⟩ ∧ changed F T t := by
  obtain ⟨P,R,hq,hs⟩ := h.atSlot
  constructor
  · rintro ⟨hr,P',t',R',hq',hs',hc⟩
    have hi := h.only m.slot (marks_mem.mpr ⟨P',t',R',hq',hs'⟩) (hm.1.2.2.2 hr)
    have ht := (marks_unique hq hq' (hs.symm.trans (hi.symm.trans hs'))).2.1
    exact ⟨by cases m; simp_all,ht.symm ▸ hc⟩
  · rintro ⟨rfl,hc⟩
    exact ⟨rfl,P,t,R,hq,hs,hc⟩

theorem Regular.replaced (A : Hub.Replacement M.scheme) (h : Regular A.y p M b d)
    (hs : UniqueExit Q B T M slot t) (hp : A.Compatible)
    (hm : m.Valid A.raw.B) (hn : m.ring ≠ A.y) :
    A.raw.Accept m b ↔ m = ⟨0,slot⟩ ∧ changed (judge B d) T t := by
  have hv := A.frame.symm.valid hm hn
  exact (A.transfer hp hn).trans ((h.classify hn hv).trans (hs.iff_change hv _))

end SmithOdd.Pairing.Schedule
