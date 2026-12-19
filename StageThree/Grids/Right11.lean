import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def right11Job := Eval.job Final.right11 Nodes.right11 list16384 p11

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof right11Pass right11Job 175033139176 1048576

theorem right11Checked :
    Final.right11.Cells Nodes.right11 (table list16384 Direct300.Verified.rows.p11) :=
  Eval.cells_of_job Final.right11 Nodes.right11 list16384 p11 right11Pass

end StageThree.Grids
