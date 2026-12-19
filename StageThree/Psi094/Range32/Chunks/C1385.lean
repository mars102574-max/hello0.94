import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1385
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3978297344
theorem step0 : Link 3978297344 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3978297344 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3978297344 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3978297344 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3978297344 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1897 (select marks 3) ⟨4374197126632147020787,4374199402783619420241,24303732420908,24303743470719,p1385,true⟩) 4376502205050764627750 4376504482505349902453 24304311871278 24304322925185 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1897 ⟨4374197126632147020787,4374199402783619420241,24303732420908,24303743470719,p1385,true⟩) 4376502205050764627750 4376504482505349902453 24304311871278 24304322925185 = true :=
  Parallel.done (i:=1897) mask leaf

end Psi094.Range32.Chunks.C1385
