import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1045
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3265265664
theorem step0 : Link 3265265664 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3265265664 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3265265664 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3265265664 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3265265664 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1557 (select marks 3) ⟨3590184995402196390204,3590186843351971568506,24086565611450,24086575268621,p1045,true⟩) 3592491052792713993499 3592492901901653116363 24087271555606 24087281216873 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1557 ⟨3590184995402196390204,3590186843351971568506,24086565611450,24086575268621,p1045,true⟩) 3592491052792713993499 3592492901901653116363 24087271555606 24087281216873 = true :=
  Parallel.done (i:=1557) mask leaf

end Psi094.Range32.Chunks.C1045
