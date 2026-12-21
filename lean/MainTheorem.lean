import ArbitraryDegree

/-! Theorem 1, with explicit constants. The output graph includes
a supplied Hamiltonian cycle and has odd degree at every vertex
by the definition of Instance. The tape length is evaluated after
normalization, including on inputs for which zero already solves LEAF. -/
namespace SmithOdd.Short.Geometry
open Cslib.Complexity Turing.MultiTapeTM Undirected Short.Tape

theorem output_bounds (M : Networks) (a : Input) :
    let p := Tape.size M (Undirected.normalize a)
    let G := (build M a).val.1
    G.vertices.Nodup ∧ G.vertices.length ≤ 1040*p ∧ G.induced.edgeFinset.card ≤ 1820*p ∧
      ∃ d, Odd d ∧ 108*p ≤ d ∧ Hubs G d := by
  let z := Undirected.normalize a
  obtain ⟨hv,hn,he⟩ := counts M z
  obtain ⟨hd,hv',he',ho⟩ := size_bounds M z
  exact ⟨hn,hv.trans_le hv',he.trans_le he',f M z + 1,⟨f M z / 2,by omega⟩,hd,degrees M z⟩

/-- One pair of polynomial maps with simultaneous guarantees on graph
size, degrees, totality, and decoding of every alternative tour. -/
theorem main :
    ∃ (M : Networks) (B : Input → Instance) (D : Input × List ℕ → List Bool),
      B = build M ∧ D = decode M ∧
      ComputableInPolyTime B encLeaf encSMITH ∧
      ComputableInPolyTime D (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, let p := Tape.size M (Undirected.normalize a)
            let G := (B a).val.1
            G.vertices.Nodup ∧ G.vertices.length ≤ 1040*p ∧ G.induced.edgeFinset.card ≤ 1820*p ∧
            ∃ d, Odd d ∧ 108*p ≤ d ∧ Hubs G d) ∧
      (∀ k, ∃ a, ∃ d > k, Odd d ∧ Hubs (B a).val.1 d) ∧
      (∀ a, ∃ q, SmithOdd.Another (B a) q) ∧
      (∀ a q, IsTour (B a).val.1 q →
        tourEdges q ≠ tourEdges (B a).val.2 → Leaf a (D (a,q))) := by
  obtain ⟨M⟩ := uniform
  exact ⟨M,build M,decode M,rfl,rfl,build_cost M,decode_cost M,output_bounds M,
    unbounded M,fun a => second_known M (Undirected.normalize a),decode_ok M⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.main
#print axioms SmithOdd.Short.Geometry.ppaHard
#print axioms SmithOdd.Short.Geometry.twoHubHard
