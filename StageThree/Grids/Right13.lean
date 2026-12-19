import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def right13Job := Eval.job Final.right13 Nodes.right13 list16384 p13

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof right13Pass right13Job 129193614896 1048576

theorem right13Checked :
    Final.right13.Cells Nodes.right13 (table list16384 Direct300.Verified.rows.p13) :=
  Eval.cells_of_job Final.right13 Nodes.right13 list16384 p13 right13Pass

end StageThree.Grids
