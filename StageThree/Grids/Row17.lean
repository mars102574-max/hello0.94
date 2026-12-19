import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def row17Job := Eval.Fourier.program Final.row17 Nodes.row17 list16384 p17

fourier_grid row17Pass row17Job 632929771952 1048576

theorem row17Checked :
    Final.row17.Cells Nodes.row17 (table list16384 Direct300.Verified.rows.p17) :=
  Eval.Fourier.cells Final.row17 Nodes.row17 list16384 p17 row17Pass

end StageThree.Grids
