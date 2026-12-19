import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1176
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3539992576
theorem step0 : Link 3539992576 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3539992576 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3539992576 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3539992576 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3539992576 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1688 (select marks 3) ⟨3892265560949621790839,3892267564425970004616,24175387704036,24175397897783,p1176,true⟩) 3894576299648555736669 3894578304404097878988 24176038878248 24176049076091 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1688 ⟨3892265560949621790839,3892267564425970004616,24175387704036,24175397897783,p1176,true⟩) 3894576299648555736669 3894578304404097878988 24176038878248 24176049076091 = true :=
  Parallel.done (i:=1688) mask leaf

end Psi094.Range32.Chunks.C1176
