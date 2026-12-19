import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def row18Job := Eval.job Final.row18 Nodes.row18 list16384 p18

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof row18Pass row18Job 632929771952 1048576

theorem row18Checked :
    Final.row18.Cells Nodes.row18 (table list16384 Direct300.Verified.rows.p18) :=
  Eval.cells_of_job Final.row18 Nodes.row18 list16384 p18 row18Pass

end StageThree.Grids
