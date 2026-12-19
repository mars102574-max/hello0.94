import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1061
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3298820096
theorem step0 : Link 3298820096 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3298820096 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3298820096 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3298820096 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3298820096 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1573 (select marks 3) ⟨3627066865700811633360,3627068732042249517399,24097806685341,24097816408048,p1061,true⟩) 3629367805820344560246 3629369673155477565118 24098505451134 24098515177937 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1573 ⟨3627066865700811633360,3627068732042249517399,24097806685341,24097816408048,p1061,true⟩) 3629367805820344560246 3629369673155477565118 24098505451134 24098515177937 = true :=
  Parallel.done (i:=1573) mask leaf

end Psi094.Range32.Chunks.C1061
