import Psi094.Final.Checks
import Psi094.Range34.Closed42
import Psi094.EM.Complete16384

/-! Conditional on the Direct300 zero certificates and the twelve signed mesh checks.
The lower real interval and the initial zero prefix have independent Lean proofs. -/
namespace StageThree
open Buthe Psi094 Psi094.Final
open Psi094.EM Psi094.EM.At8192 Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 262144

theorem initial : Initial list16384 :=
  Initial.of_segments segment749 segment2056 segment4476 segment9856 exact16384

variable {v : Direct300.Rows}

theorem full (z : Direct300.Results v) (g : Checks list16384 v) :
    PsiBoundOn 11 (10^19) :=
  from_checks Range34.psiBoundOn_11_10000000000 initial z g

theorem target (z : Direct300.Results v) (g : Checks list16384 v) :
    PsiBoundOn (10^7) (10^19) :=
  Final.restrict (full z g)

#print axioms target
end StageThree
