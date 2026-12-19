import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1533
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4288675840
theorem step0 : Link 4288675840 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4288675840 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4288675840 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4288675840 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4288675840 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2045 (select marks 3) ⟨4715443391843656195207,4715445885311380680333,24386331882389,24386343538408,p1533,true⟩) 4717744060202596136277 4717746555093248333265 24386869407055 24386881067170 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2045 ⟨4715443391843656195207,4715445885311380680333,24386331882389,24386343538408,p1533,true⟩) 4717744060202596136277 4717746555093248333265 24386869407055 24386881067170 = true :=
  Parallel.done (i:=2045) mask leaf

end Psi094.Range32.Chunks.C1533
