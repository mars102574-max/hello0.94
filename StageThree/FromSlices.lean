import StageThree
import Direct300.Verified

/-! Available after all window proofs. Only the signed grid checks remain. -/
namespace StageThree
open Buthe Psi094.Final Psi094.EM.At16384 Direct300.Verified
set_option autoImplicit false

theorem fromSlices (g : Checks list16384 Direct300.Verified.rows) :
    PsiBoundOn 11 (10^19) :=
  StageThree.full Direct300.Verified.results g

#print axioms fromSlices
end StageThree
