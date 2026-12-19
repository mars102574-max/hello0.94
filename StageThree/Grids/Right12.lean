import Grids.Prefixes

namespace StageThree.Grids
open Psi094 Psi094.Final Psi094.EM.At16384
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

def right12Job := Eval.Fourier.program Final.right12 Nodes.right12 list16384 p12

fourier_grid right12Pass right12Job 280829357576 1048576

theorem right12Checked :
    Final.right12.Cells Nodes.right12 (table list16384 Direct300.Verified.rows.p12) :=
  Eval.Fourier.cells Final.right12 Nodes.right12 list16384 p12 right12Pass

end StageThree.Grids
