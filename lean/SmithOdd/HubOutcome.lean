module
public import SmithOdd.HubMarkers

/-! Reduce the physical answer relation to changes of the logical event
predicates at markers which do not feed a storage word. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network

variable {D : ℕ → Prop} {n i : ℕ} {W E : Wiring} {B : Address} {T : Table}
  {Q P R : List Event} {t : Event} {d : Bank} {M : Hub.Memory}
  {b : ℕ → Bool} {m : Hub.Move}

structure Checked (p : Plan n W D T B Q) (M : Hub.Memory) (b : ℕ → Bool) (d : Bank) : Prop where
  root : M.root = p.root
  line : Line n D B d
  sound : Sound D T (judge B d)
  correct : ∀ q ∈ Q, Correct (judge B d) T q
  external : Supplies n D d (M.external b)
  beginFalse : ¬ listPass (judge B d) T p.first
  endFalse : ¬ listPass (judge B d) T p.last
  children : ∀ y ∈ M.children, ∃ P t R, Q = P ++ t :: R ∧
    y = marker B (beforeJobs T P t) ∧
    Placed M y b n D B (middle T t (rev t)) (main t) (distinguished T t).1

def publicMove (B : Address) (T : Table) (Q : List Event) (F : Judge) (m : Hub.Move) :=
  m.ring = 0 ∧ ∃ P t R, Q = P ++ t :: R ∧
    m.slot = marker B (beforeJobs T P t) ∧ changed F T t

variable {p : Plan n W D T B Q}

theorem Checked.flat (h : Checked p M b d) (hi : i ∈ M.children) :
    M.Oriented i b := by
  obtain ⟨P,t,R,rfl,rfl,hp⟩ := h.children _ hi
  exact p.oriented h.root h.line hp

theorem Sequence.final {L R : Keys} (h : Sequence D T L Q R)
    (hn : Q ≠ []) : Prepared D T R := by
  have aux {A C : Keys} (hh : Sequence D T A [] C) : A = C := by cases hh; rfl
  induction h with
  | nil => contradiction
  | @cons q Q M hc ht ih =>
    by_cases hQ : Q = []
    · subst Q
      exact aux ht ▸ hc.after
    exact ih hQ

theorem Checked.no_idle (h : Checked p M b d) :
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

theorem Checked.root_exit (h : Checked p M b d) (hm : m.Valid M.scheme.shape.board)
    (hr : m.ring = 0) (hs : m.slot % 2 = 1) :
    M.scheme.build.Accept m b ↔ publicMove B T Q (judge B d) m := by
  have he : m.slot = 2*(m.slot/2)+1 := by omega
  rw [M.scheme.exit hm he,M.root_iff hr,M.root_iff hr,h.root,
    show p.root.n = n from rfl,p.classify_passes h.line h.sound h.correct h.external,
    publicMove,and_iff_right hr]
  unfold atMarker
  rw [← he]

theorem Checked.classify (h : Checked p M b d) (hm : m.Valid M.scheme.shape.board) :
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
    exact iff_of_false (M.no_child hm hc (h.flat hc)) (fun he => hn he.1)

theorem Plan.public_valid (p : Plan n W D T B (P ++ t :: R)) (hm : M.root = p.root)
    (he : marker B (beforeJobs T P t) ∉ M.children) :
    Hub.Move.Valid ⟨0,marker B (beforeJobs T P t)⟩ M.scheme.shape.board := by
  obtain ⟨k,hk,hpos,_⟩ := p.boundary
  refine ⟨⟨M.scheme.shape.board.root,?_,fun _ => rfl,fun _ => he⟩,.inr ?_⟩
  · change marker B (beforeJobs T P t) < (M.word 0).size
    rw [M.root_word,hm,hpos,Hub.Word.size,ringSize]
    omega
  · change marker B (beforeJobs T P t) % 2 = 1
    omega

end SmithOdd.Pairing.Schedule
