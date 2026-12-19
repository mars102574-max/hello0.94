import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1283
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3764387840
theorem step0 : Link 3764387840 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3764387840 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3764387840 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3764387840 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3764387840 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1795 (select marks 3) ⟨4139019170705296237879,4139021308446238698550,24242964121697,24242974753716,p1283,true⟩) 4141322353945188893197 4141324493071877000746 24243576490042 24243587126157 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1795 ⟨4139019170705296237879,4139021308446238698550,24242964121697,24242974753716,p1283,true⟩) 4141322353945188893197 4141324493071877000746 24243576490042 24243587126157 = true :=
  Parallel.done (i:=1795) mask leaf

end Psi094.Range32.Chunks.C1283
