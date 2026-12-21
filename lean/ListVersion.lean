import ShortComplete
import SmithOdd.HubVerifier

/-! The same search hardness holds if the solver returns an encoded
list of vertices. The reduction to that convention uses only the generic
solution encoders in SmithOdd.HubVerifier. -/
namespace SmithOdd.Short.Geometry
open Cslib.Complexity

theorem list_ppaHard : SearchHard @PPA encSMITH ListAnswer :=
  ppaHard.trans reduces_list

end SmithOdd.Short.Geometry

#print axioms SmithOdd.Short.Geometry.list_ppaHard
#print axioms SmithOdd.SMITH_odd_mem_FNP
