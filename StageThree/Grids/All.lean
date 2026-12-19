import Grids.Left11
import Grids.Right11
import Grids.Left12
import Grids.Right12
import Grids.Left13
import Grids.Right13
import Grids.Row14
import Grids.Row15
import Grids.Row16
import Grids.Row17
import Grids.Row18
import Grids.Row19

namespace StageThree.Grids
open Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 524288

theorem allChecks : Checks list16384 Direct300.Verified.rows where
  left11 := left11Checked
  right11 := right11Checked
  left12 := left12Checked
  right12 := right12Checked
  left13 := left13Checked
  right13 := right13Checked
  row14 := row14Checked
  row15 := row15Checked
  row16 := row16Checked
  row17 := row17Checked
  row18 := row18Checked
  row19 := row19Checked

#print axioms allChecks
end StageThree.Grids
