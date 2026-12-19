import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1044
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3263168512
theorem step0 : Link 3263168512 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3263168512 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3263168512 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3263168512 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3263168512 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1556 (select marks 3) ⟨3587880161766506850676,3587882008558268170766,24085859213747,24085868866822,p1044,true⟩) 3590184995402196390204 3590186843351971568506 24086565611450 24086575268621 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1556 ⟨3587880161766506850676,3587882008558268170766,24085859213747,24085868866822,p1044,true⟩) 3590184995402196390204 3590186843351971568506 24086565611450 24086575268621 = true :=
  Parallel.done (i:=1556) mask leaf

end Psi094.Range32.Chunks.C1044
