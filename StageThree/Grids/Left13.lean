import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def left13Job := Eval.Fourier.program Final.left13 Nodes.left13 list16384 p13

fourier_grid left13Pass left13Job 503736158096 1048576

theorem left13Checked :
    Final.left13.Cells Nodes.left13 (table list16384 Direct300.Verified.rows.p13) :=
  Eval.Fourier.cells Final.left13 Nodes.left13 list16384 p13 left13Pass

end StageThree.Grids
