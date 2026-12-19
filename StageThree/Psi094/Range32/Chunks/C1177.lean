import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1177
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3542089728
theorem step0 : Link 3542089728 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3542089728 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3542089728 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3542089728 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3542089728 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1689 (select marks 3) ⟨3894576299648555736669,3894578304404097878988,24176038878248,24176049076091,p1177,true⟩) 3896874021286882058937 3896876027072223394589 24176689667032 24176699868971 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1689 ⟨3894576299648555736669,3894578304404097878988,24176038878248,24176049076091,p1177,true⟩) 3896874021286882058937 3896876027072223394589 24176689667032 24176699868971 = true :=
  Parallel.done (i:=1689) mask leaf

end Psi094.Range32.Chunks.C1177
