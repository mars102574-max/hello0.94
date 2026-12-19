import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1383
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3974103040
theorem step0 : Link 3974103040 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3974103040 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3974103040 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3974103040 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3974103040 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1895 (select marks 3) ⟨4369588459470950776090,4369590732817673437420,24302572603232,24302583644851,p1383,true⟩) 4371895991941494405845 4371898266390587769030 24303152665000 24303163710715 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1895 ⟨4369588459470950776090,4369590732817673437420,24302572603232,24302583644851,p1383,true⟩) 4371895991941494405845 4371898266390587769030 24303152665000 24303163710715 = true :=
  Parallel.done (i:=1895) mask leaf

end Psi094.Range32.Chunks.C1383
