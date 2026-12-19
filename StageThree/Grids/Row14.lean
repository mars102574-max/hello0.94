import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def row14Job := Eval.job Final.row14 Nodes.row14 list16384 p15

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof row14Pass row14Job 632929771952 1048576

theorem row14Checked :
    Final.row14.Cells Nodes.row14 (table list16384 Direct300.Verified.rows.p15) :=
  Eval.cells_of_job Final.row14 Nodes.row14 list16384 p15 row14Pass

end StageThree.Grids
