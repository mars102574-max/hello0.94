import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def row19Job := Eval.job Final.row19 Nodes.row19 list16384 p19

-- The domain is [0, cells). The final argument only controls subdivision.
grid_proof row19Pass row19Job 632929771960 1048576

theorem row19Checked :
    Final.row19.Cells Nodes.row19 (table list16384 Direct300.Verified.rows.p19) :=
  Eval.cells_of_job Final.row19 Nodes.row19 list16384 p19 row19Pass

end StageThree.Grids
