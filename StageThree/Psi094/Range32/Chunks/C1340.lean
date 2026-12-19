import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1340
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3883925504
theorem step0 : Link 3883925504 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3883925504 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3883925504 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3883925504 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3883925504 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1852 (select marks 3) ⟨4270448857539951280882,4270451071898968710148,24277335943657,24277346809148,p1340,true⟩) 4272754625518868336852 4272756841328992604004 24277929469810 24277940339397 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1852 ⟨4270448857539951280882,4270451071898968710148,24277335943657,24277346809148,p1340,true⟩) 4272754625518868336852 4272756841328992604004 24277929469810 24277940339397 = true :=
  Parallel.done (i:=1852) mask leaf

end Psi094.Range32.Chunks.C1340
