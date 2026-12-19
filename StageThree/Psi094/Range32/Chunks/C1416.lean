import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1416
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4043309056
theorem step0 : Link 4043309056 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4043309056 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4043309056 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4043309056 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4043309056 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1928 (select marks 3) ⟨4445662029550095150869,4445664349819173729847,24321554885590,24321566062377,p1416,true⟩) 4447960479590678566737 4447962801614815463216 24322125021445 24322136202328 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1928 ⟨4445662029550095150869,4445664349819173729847,24321554885590,24321566062377,p1416,true⟩) 4447960479590678566737 4447962801614815463216 24322125021445 24322136202328 = true :=
  Parallel.done (i:=1928) mask leaf

end Psi094.Range32.Chunks.C1416
