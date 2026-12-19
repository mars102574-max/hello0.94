import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def row16Job := Eval.job Final.row16 Nodes.row16 list16384 p16

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof row16Pass row16Job 632929771960 1048576

theorem row16Checked :
    Final.row16.Cells Nodes.row16 (table list16384 Direct300.Verified.rows.p16) :=
  Eval.cells_of_job Final.row16 Nodes.row16 list16384 p16 row16Pass

end StageThree.Grids
