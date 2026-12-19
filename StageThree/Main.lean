import FromSlices
import Grids.All

/-! This entry point requires the compiled zero certificates and the twelve
exhaustive grid proofs. A failed check prevents the dependent build. -/
namespace StageThree
set_option autoImplicit false
set_option maxRecDepth 524288

theorem main : Buthe.PsiBoundOn 11 (10^19) :=
  StageThree.fromSlices StageThree.Grids.allChecks

theorem aboveStageOne : Buthe.PsiBoundOn (10^7) (10^19) :=
  Psi094.Final.restrict main

#print axioms main
#print axioms aboveStageOne
end StageThree
