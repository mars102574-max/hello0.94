import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1271
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3739222016
theorem step0 : Link 3739222016 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3739222016 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3739222016 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3739222016 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3739222016 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1783 (select marks 3) ⟨4111352194502494499842,4111354317075239263214,24235588974887,24235599557754,p1271,true⟩) 4113657294776986171480 4113659418723225145469 24236205463471 24236216050434 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1783 ⟨4111352194502494499842,4111354317075239263214,24235588974887,24235599557754,p1271,true⟩) 4113657294776986171480 4113659418723225145469 24236205463471 24236216050434 = true :=
  Parallel.done (i:=1783) mask leaf

end Psi094.Range32.Chunks.C1271
