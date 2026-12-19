import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1125
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3433037824
theorem step0 : Link 3433037824 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3433037824 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3433037824 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3433037824 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3433037824 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1637 (select marks 3) ⟨3774641932504973771327,3774643873731549423860,24141655799961,24141665784812,p1125,true⟩) 3776944595550949694414 3776946538004999011186 24142327255107 24142337244054 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1637 ⟨3774641932504973771327,3774643873731549423860,24141655799961,24141665784812,p1125,true⟩) 3776944595550949694414 3776946538004999011186 24142327255107 24142337244054 = true :=
  Parallel.done (i:=1637) mask leaf

end Psi094.Range32.Chunks.C1125
