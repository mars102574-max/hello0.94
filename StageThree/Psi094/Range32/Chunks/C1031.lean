import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1031
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3235905536
theorem step0 : Link 3235905536 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3235905536 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3235905536 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3235905536 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3235905536 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1543 (select marks 3) ⟨3557905867875699147742,3557907699510749122904,24076634503884,24076644103711,p1031,true⟩) 3560210529348855168943 3560212362211888409431 24077346851185 24077356455108 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1543 ⟨3557905867875699147742,3557907699510749122904,24076634503884,24076644103711,p1031,true⟩) 3560210529348855168943 3560212362211888409431 24077346851185 24077356455108 = true :=
  Parallel.done (i:=1543) mask leaf

end Psi094.Range32.Chunks.C1031
