import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1358
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3921674240
theorem step0 : Link 3921674240 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3921674240 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3921674240 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3921674240 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3921674240 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1870 (select marks 3) ⟨4311938051786751740711,4311940290404829534667,24287970700780,24287981639999,p1358,true⟩) 4314239546774967975186 4314241787053189264968 24288558515350 24288569458665 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1870 ⟨4311938051786751740711,4311940290404829534667,24287970700780,24287981639999,p1358,true⟩) 4314239546774967975186 4314241787053189264968 24288558515350 24288569458665 = true :=
  Parallel.done (i:=1870) mask leaf

end Psi094.Range32.Chunks.C1358
