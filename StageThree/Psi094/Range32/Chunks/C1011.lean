import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1011
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3193962496
theorem step0 : Link 3193962496 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3193962496 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3193962496 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3193962496 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3193962496 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1523 (select marks 3) ⟨3511787898977332569833,3511789708219935064607,24062289772626,24062299290533,p1011,true⟩) 3514096349238128693905 3514098159765534424052 24063011471421 24063020993424 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1523 ⟨3511787898977332569833,3511789708219935064607,24062289772626,24062299290533,p1011,true⟩) 3514096349238128693905 3514098159765534424052 24063011471421 24063020993424 = true :=
  Parallel.done (i:=1523) mask leaf

end Psi094.Range32.Chunks.C1011
