import ActivePath
/-! Transfer an exterior cut to a genuine recoloring of the graph.
The only nonlocal premise now concerns the program, the data contacts
and the bridges. There are no graph or matching hypotheses in this premise. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable (M : Networks) (z : Known)
def Exposure (D : Pairing.Wiring) (b : ℕ → Bool) (i : ℕ) (E : Window) :=
  ∀ w : Color ℕ, E.allows w →
    ∃ (f g : Color ℕ) (p : Palette),
    program M z f g ∧ Punctured (L M z) i g ∧ Bridges M z D f g p ∧
    (∀ j ∈ markers M z, j ≠ i → Respects (signals M z j (b j)) (feed (g j) (p j))) ∧
    f 0 = w (E.port 0) ∧
    (∀ k ∈ positive (chain M z i).ring.r, p i k = w (E.port k)) ∧
    ((∀ k < Slots.span M z, f k = f 0) → (∀ k ≤ 2*L M z, g k = f 0) →
      (∀ j ∈ markers M z, ∀ k ∈ positive (chain M z j).ring.r, p j k = f 0) →
      ∀ k < E.width, w k = f 0)

def Openings (D : Pairing.Wiring) :=
  ∀ i ∈ markers M z, ∀ b, ∃ e t x, Exposure M z D b i ((chain M z i).exterior e t x)

variable {M z} {v : Move} {a i : ℕ} {d : Code} {D : Pairing.Wiring}
  {u f g t : Color ℕ} {p : Palette} {E : Window}

theorem read_uniform {c : Bool}
    (ha : (frame M z).Access t f g p) (ht : Within (ends (skeleton M z ++ D)) t c) :
    (∀ k < Slots.span M z, f k = c) ∧ (∀ k ≤ 2*L M z, g k = c) ∧
    (∀ j ∈ markers M z, ∀ k ∈ positive (chain M z j).ring.r, p j k = c) := by
  have hw (x) (hx : x ∈ ends (loom M z)) : t x = c :=
    ht x (by rw [ends_append,skeleton,ends_append]; exact List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [← congrFun ha.1 k]
    exact hw _ ((loom_ends M z).mem_iff.mpr
      (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hk))))))
  · intro k hk
    rw [← ha.2.1 k (by rw [end_slot]; omega)]
    exact hw _ ((loom_ends M z).mem_iff.mpr (.tail _ (.tail _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by unfold R; omega)))))))
  · intro j hj k hk
    rw [← ha.2.2 j k]
    apply ht
    rw [ends_append,List.mem_append,(skeleton_ends M z).mem_iff]
    exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      ((bank_mem M z _).mpr ⟨_,hj,_,hk,rfl⟩))))

theorem Frame.Round.congr {F : Frame} {c : Bool} {m : ℕ → Bool} (hr : F.Round i c m f)
    (hi : i ∈ F.B.children) (he : ∀ k < F.B.size i, g k = f k) : F.Round i c m g := by
  exact ⟨fun k hk hm => (he _ hk).trans ((hr.1 _ hk hm).trans (he _ (F.B.next_lt hk)).symm),
    fun h => (he _ (F.lt11 hi)).trans ((hr.2 h).trans (he _ (F.lt17 hi)).symm)⟩

attribute [local irreducible] program Slots.commands Slots.input Slots.data

theorem active_lift {A : (frame M z).PairedEnds}
    (hm : Frame.Matching A a d) (hv : (frame M z).Hole a v) (hr : v.ring ≠ 0)
    (hex : Exposure M z D (fun i => ((board M z).read d).bit i 0) v.ring E) :
    Lift (frame M z) (skeleton M z ++ D) a (state d).missing (chain M z v.ring).ring E
      (activeW M z v d) := by
  let F := frame M z
  let C := (chain M z v.ring).ring
  let B := (board M z).read d
  let b (i : ℕ) := B.bit i 0
  have hi := ((board M z).mem_rings.mp hv.free.1).resolve_left hr
  obtain ⟨hn,hl⟩ := chain_size M z hi
  intro w h hbind hw hh
  obtain ⟨f,g,p,hp,ho,hd,hs,hf,hpin,hflat⟩ := hex w hw
  have h0 : f 0 = h 0 := hf.trans (hbind _ C.many)
  obtain ⟨q,hs0,he,hg,hline⟩ := ho.route f
  let r (j : ℕ) (k : ℕ) := if j = v.ring then h (C.r+k)
    else Frame.realized (chain M z j).response (b j) (feed (g j) (p j)) k
  obtain ⟨u,hu,hc⟩ := F.fill q r
  have hu0 : u 0 = f 0 := (hu 0 (Nat.zero_le _)).trans hs0
  obtain ⟨t,hat,hac,hlm⟩ := put_active (p := p) hv hr hu hs0 he hg hp
  have hrow (k) (hk : k < F.B.size v.ring) : F.row u v.ring k = h (C.r+k) := by
    simp only [hc _ hi _ hk,r,ite_eq_left rfl]
  have others (j) (hj : j ∈ markers M z) (hne : j ≠ v.ring) :
      F.Passive j (b j) u ∧ Respects (piece M z j) t := by
    apply lift_child (b := b) hj hv hne hat hac _ (hs j hj hne)
    · intro k hk
      exact (hc j hj k hk).trans (ite_eq_right hne)
    · exact (hu (j+1) (F.B.bound _ hj)).trans (hg j (marker_lt hj) hne).symm
  have hz : v.slot ≠ 0 := fun eq => hr (hv.free.2.2.1 eq)
  obtain ⟨hcy,hch,hbody⟩ := (C.active_iff h v.slot hz (F.chordBit d v.ring)
    (B.bit v.ring)).mp hh
  have ha := ((Frame.round_iff (F := F) hn hl h _ _).mpr ⟨hcy,hch⟩).congr hi hrow
  have ht : Respects (piece M z v.ring) t := by
    exact (piece_active hv hr hat (hu0.trans h0) hrow (fun j hj =>
      (hac.2.2 v.ring j).trans ((hpin j hj).trans (hbind j (positive_mem.mp hj).2)))).mpr hbody
  refine ⟨u,t,(hm.active_iff hv hr).mpr ⟨Frame.path_line hu hline,ha,
    fun j hj hj' => (others j hj hj').1⟩,(whole_iff M z D t).mpr
    ⟨⟨hlm,?_⟩,hd _ hac⟩,hat,?_⟩
  · intro j hj
    by_cases hx : j = v.ring
    · subst j; exact ht
    exact (others j hj hx).2
  intro hU hT
  rw [hu0] at hT
  obtain ⟨h1,h2,h3⟩ := read_uniform hac hT
  refine ⟨fun k hk => (hflat h1 h2 h3 k hk).trans h0,?_⟩
  intro k hk
  by_cases hx : k < C.r
  · by_cases eq : k = 0
    · subst k; rfl
    have hpos := positive_mem.mpr ⟨Nat.pos_of_ne_zero eq,hx⟩
    exact (hbind k hx).symm.trans ((hpin k hpos).symm.trans ((h3 _ hi k hpos).trans h0))
  obtain ⟨j,rfl⟩ : ∃ j, k = C.r+j := ⟨k-C.r,by omega⟩
  have hj : j < F.B.size v.ring := by rw [← hn]; exact Nat.lt_of_add_lt_add_left hk
  exact (hrow _ hj).symm.trans ((hU _ (F.B.pos_mem (F.B.child hi) hj)).trans (hu0.trans h0))

def assemble (h : Links M z D) (ho : Openings M z D) : Diagram M z where
  W := skeleton M z
  D := D
  cover := cover M z h.ports
  passive _ _ _ hv hd hr hb := passive_test h hv hd hr hb
  active := by
    intro A a v d hm hv hr
    have hi := ((board M z).mem_rings.mp hv.free.1).resolve_left hr
    obtain ⟨e,t,x,hex⟩ := ho v.ring hi (fun i => ((board M z).read d).bit i 0)
    exact ⟨e,t,x,active_lift hm hv hr hex⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.active_lift
#print axioms SmithOdd.Short.Geometry.assemble
