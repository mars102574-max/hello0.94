import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1197
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3584032768
theorem step0 : Link 3584032768 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3584032768 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3584032768 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3584032768 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3584032768 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1709 (select marks 3) ⟨3940694811197236627480,3940696840441233815638,24188982024700,24188992304463,p1197,true⟩) 3943000329954113865298 3943002360366747850527 24189625199659 24189635483518 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1709 ⟨3940694811197236627480,3940696840441233815638,24188982024700,24188992304463,p1197,true⟩) 3943000329954113865298 3943002360366747850527 24189625199659 24189635483518 = true :=
  Parallel.done (i:=1709) mask leaf

end Psi094.Range32.Chunks.C1197
