import SmithOdd

open Cslib.Complexity SmithOdd Turing.MultiTapeTM

example : SearchHard @PPA encSMITH ListAnswer := SMITH_odd_list_ppaHard
example : SearchHard @PPA TwoHubs.enc (fun x => ListAnswer x.val) := TwoHubs.list_ppaHard
example : UL.S_lem_4_1 := CubeFormula.colored_cube_correspondence

#print SmithOdd.AllOdd
#print SmithOdd.Instance
#print SmithOdd.IsTour
#print SmithOdd.TwoHubs.Shape
#print SmithOdd.Another
#check SmithOdd.TwoHubs.all_instances_and_all_tours
#print axioms SmithOdd.TwoHubs.all_instances_and_all_tours
#print axioms SmithOdd.TwoHubs.list_ppaHard
#print axioms SmithOdd.TwoHubs.ppaHard
#print axioms SmithOdd.SMITH_odd_ppaHard
#print axioms SmithOdd.SMITH_odd_list_ppaHard
#print axioms SmithOdd.CubeFormula.colored_cube_correspondence
