import Share

/-! Deterministic output for comparison against the Python implementation.
Use disjoint number ranges for external pins and physical positions. -/
open SmithOdd SmithOdd.Hub
#eval IO.println s!"before {repr Fast.before}"
#eval IO.println s!"after {repr Fast.after}"
#eval IO.println s!"ports {repr ((List.range 14).map Fast.port)}"
#eval do
  for a in [false,true] do
    IO.println s!"folded {repr (Fast.folded a)}"
    IO.println s!"shared {repr (Fast.shared a)}"
    for t in [false,true] do
      for x in [false,true] do
        IO.println s!"local {repr (Fast.localOpen a t x)}"
        IO.println s!"outside {repr (Fast.outside a t x)}"
        for y in [false,true] do
          IO.println s!"data {repr (Fast.data a t x y)}"
#eval do
  for k in [0,1,2,3,10,21] do
    let C := CompactChain.build k
    IO.println s!"size {C.ring.n}"
    IO.println s!"wires {repr (CompactChain.emit id (1000+·) k)}"
    for y in [false,true] do
      IO.println s!"target {repr (C.response.target (!y))}"
