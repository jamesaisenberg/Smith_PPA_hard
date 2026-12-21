import ShortComplete

/-! Name both maps rather than extracting witnesses from a reducibility proof.
The graph in the size theorem and the one in the decoder are identical. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Cslib.Complexity Turing.MultiTapeTM Short.Tape
variable (M : Networks)

def family := (realization M).compiler.family
def build (a : Input) : Instance := Double.build ((family M).input (Undirected.normalize a))

def decodeKnown (q : Known × List ℕ) : List Bool :=
  let F := family M
  let p := Double.Marked.recover (F.input q.1).p q.2
  unpack q.1.val ((realization M).compiler.read (q.1,(F.wires q.1).decode p))

def decode (q : Input × List ℕ) : List Bool :=
  Undirected.recover (q.1,decodeKnown M (Undirected.normalize q.1,q.2))

theorem family_cost : (family M).Poly encKnown :=
  ((realization M).compiler_poly (graph_cost M)).wiring

theorem input_cost : ComputableInPolyTime (family M).input encKnown Double.encInput :=
  (family_cost M).wires.input (family_cost M).initial (family M).valid

theorem build_cost : ComputableInPolyTime (build M) encLeaf encSMITH :=
  Double.build_poly.comp ((input_cost M).comp normalize_poly)

attribute [local irreducible] realization
set_option maxHeartbeats 1000000 in
theorem decodeKnown_cost : ComputableInPolyTime (decodeKnown M)
    (encProd encKnown Double.encTour) encBits := by
  have hx := ComputableInPolyTime.fst encKnown Double.encTour
  have hy := ComputableInPolyTime.snd encKnown Double.encTour
  have hr := Double.recover_poly.comp ((Double.p_poly.comp ((input_cost M).comp hx)).prod hy)
  have hd := (family_cost M).wires.decode.comp (hx.prod hr)
  have hh := ((realization M).compiler_poly (graph_cost M)).read.comp (hx.prod hd)
  exact unpack_poly.comp (hx.prod hh)

theorem decode_cost : ComputableInPolyTime (decode M)
    (encProd encLeaf (encList encNat)) encBits := by
  have hx := ComputableInPolyTime.fst encLeaf Double.encTour
  have hy := ComputableInPolyTime.snd encLeaf Double.encTour
  exact recover_poly.comp (hx.prod ((decodeKnown_cost M).comp ((normalize_poly.comp hx).prod hy)))

theorem second_known (z : Known) : ∃ p, SmithOdd.Another (Double.build ((family M).input z)) p := by
  obtain ⟨s,hs⟩ := find_total z
  let B := (realization M).compiler
  have hn : (family M).New z (state (B.emit z s)) := (B.new_iff z _).mpr ⟨s,hs,rfl⟩
  let X := (family M).input z
  exact (hasWitness_iff _).mp ((X.M.doubled_iff X.odd X.route).mpr ((family M).complete z hn))

theorem decodeKnown_ok (z : Known) (p : List ℕ)
    (hp : SmithOdd.Another (Double.build ((family M).input z)) p) : Other z (decodeKnown M (z,p)) := by
  let X := (family M).input z
  let q := Double.Marked.recover X.p p
  obtain ⟨ht,hm,hh⟩ := X.M.recover_ok X.odd X.route hp
  let B := (realization M).compiler
  let d := ((family M).wires z).decode q
  have hn : (family M).New z (state d) := (family M).sound z ht hm hh
  obtain ⟨s,hs,he⟩ := (B.new_iff z d).mp hn
  change Other z (unpack z.val (B.read (z,d)))
  rw [B.inverse z d s hs.1 he]
  exact ((find_iff z s).mp hs).1

theorem decode_ok (a : Input) (p : List ℕ) (ht : IsTour (build M a).val.1 p)
    (hne : tourEdges p ≠ tourEdges (build M a).val.2) : Leaf a (decode M (a,p)) := by
  have hh := decodeKnown_ok M (Undirected.normalize a) p ⟨ht,hne⟩
  cases ha : known a with
  | false => simpa [decode,Undirected.recover,ha] using zero_solves ha
  | true => simpa [decode,Undirected.recover,Other,Undirected.normalize,ha] using hh

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.build_cost
#print axioms SmithOdd.Short.Geometry.decode_cost
#print axioms SmithOdd.Short.Geometry.decode_ok
