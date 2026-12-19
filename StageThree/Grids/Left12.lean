import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def left12Job := Eval.job Final.left12 Nodes.left12 list16384 p12

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof left12Pass left12Job 352100415408 1048576

theorem left12Checked :
    Final.left12.Cells Nodes.left12 (table list16384 Direct300.Verified.rows.p12) :=
  Eval.cells_of_job Final.left12 Nodes.left12 list16384 p12 left12Pass

end StageThree.Grids
