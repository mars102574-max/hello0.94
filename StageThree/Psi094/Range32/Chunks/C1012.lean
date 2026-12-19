import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1012
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3196059648
theorem step0 : Link 3196059648 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3196059648 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3196059648 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3196059648 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3196059648 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1524 (select marks 3) ⟨3514096349238128693905,3514098159765534424052,24063011471421,24063020993424,p1012,true⟩) 3516402474501603649956 3516404286085422504423 24063732696817 24063742222916 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1524 ⟨3514096349238128693905,3514098159765534424052,24063011471421,24063020993424,p1012,true⟩) 3516402474501603649956 3516404286085422504423 24063732696817 24063742222916 = true :=
  Parallel.done (i:=1524) mask leaf

end Psi094.Range32.Chunks.C1012
