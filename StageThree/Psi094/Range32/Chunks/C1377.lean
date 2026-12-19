import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1377
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3961520128
theorem step0 : Link 3961520128 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3961520128 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3961520128 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3961520128 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3961520128 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1889 (select marks 3) ⟨4355756948681075660018,4355759213576660132811,24299085791424,24299096808467,p1377,true⟩) 4358065875430162443650 4358068141426777678792 24299667695156 24299678716295 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1889 ⟨4355756948681075660018,4355759213576660132811,24299085791424,24299096808467,p1377,true⟩) 4358065875430162443650 4358068141426777678792 24299667695156 24299678716295 = true :=
  Parallel.done (i:=1889) mask leaf

end Psi094.Range32.Chunks.C1377
