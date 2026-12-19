import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1339
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3881828352
theorem step0 : Link 3881828352 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3881828352 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3881828352 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3881828352 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3881828352 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1851 (select marks 3) ⟨4268141652810101275827,4268143865899968369062,24276742096937,24276752958332,p1339,true⟩) 4270448857539951280882 4270451071898968710148 24277335943657 24277346809148 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1851 ⟨4268141652810101275827,4268143865899968369062,24276742096937,24276752958332,p1339,true⟩) 4270448857539951280882 4270451071898968710148 24277335943657 24277346809148 = true :=
  Parallel.done (i:=1851) mask leaf

end Psi094.Range32.Chunks.C1339
