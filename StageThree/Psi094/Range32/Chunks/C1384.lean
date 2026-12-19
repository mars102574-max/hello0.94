import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1384
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3976200192
theorem step0 : Link 3976200192 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3976200192 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3976200192 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3976200192 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3976200192 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1896 (select marks 3) ⟨4371895991941494405845,4371898266390587769030,24303152665000,24303163710715,p1384,true⟩) 4374197126632147020787 4374199402783619420241 24303732420908 24303743470719 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1896 ⟨4371895991941494405845,4371898266390587769030,24303152665000,24303163710715,p1384,true⟩) 4374197126632147020787 4374199402783619420241 24303732420908 24303743470719 = true :=
  Parallel.done (i:=1896) mask leaf

end Psi094.Range32.Chunks.C1384
