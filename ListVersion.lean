module

public import ShortComplete
public import SmithOdd.HubVerifier

@[expose] public section

/-! The same search hardness holds if the solver returns an encoded
list of vertices. The reduction to that convention uses only the generic
solution encoders in SmithOdd.HubVerifier. -/
namespace SmithOdd.Short.Geometry
open Cslib.Complexity

theorem list_ppaHard : SearchHard @PPA encSMITH ListAnswer :=
  ppaHard.trans reduces_list

end SmithOdd.Short.Geometry
