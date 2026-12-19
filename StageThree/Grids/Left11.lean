import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def left11Job := Eval.job Final.left11 Nodes.left11 list16384 p11

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof left11Pass left11Job 457896633808 1048576

theorem left11Checked :
    Final.left11.Cells Nodes.left11 (table list16384 Direct300.Verified.rows.p11) :=
  Eval.cells_of_job Final.left11 Nodes.left11 list16384 p11 left11Pass

end StageThree.Grids
