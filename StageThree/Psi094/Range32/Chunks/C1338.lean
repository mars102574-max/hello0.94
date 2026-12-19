import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1338
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3879731200
theorem step0 : Link 3879731200 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3879731200 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3879731200 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3879731200 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3879731200 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1850 (select marks 3) ⟨4265830911758117854514,4265833123215112322289,24276147929303,24276158786602,p1338,true⟩) 4268141652810101275827 4268143865899968369062 24276742096937 24276752958332 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1850 ⟨4265830911758117854514,4265833123215112322289,24276147929303,24276158786602,p1338,true⟩) 4268141652810101275827 4268143865899968369062 24276742096937 24276752958332 = true :=
  Parallel.done (i:=1850) mask leaf

end Psi094.Range32.Chunks.C1338
