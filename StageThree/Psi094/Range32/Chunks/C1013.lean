import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1013
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3198156800
theorem step0 : Link 3198156800 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3198156800 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3198156800 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3198156800 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3198156800 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1525 (select marks 3) ⟨3516402474501603649956,3516404286085422504423,24063732696817,24063742222916,p1013,true⟩) 3518706888148508216443 3518708700788665240957 24064453449433 24064462979628 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1525 ⟨3516402474501603649956,3516404286085422504423,24063732696817,24063742222916,p1013,true⟩) 3518706888148508216443 3518708700788665240957 24064453449433 24064462979628 = true :=
  Parallel.done (i:=1525) mask leaf

end Psi094.Range32.Chunks.C1013
