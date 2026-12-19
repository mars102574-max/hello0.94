import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1091
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3361734656
theorem step0 : Link 3361734656 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3361734656 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3361734656 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3361734656 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3361734656 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1603 (select marks 3) ⟨3696237502249392308252,3696239403158818364415,24118578862975,24118588708562,p1091,true⟩) 3698548516933845958462 3698550418947503952623 24119264555457 24119274405140 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1603 ⟨3696237502249392308252,3696239403158818364415,24118578862975,24118588708562,p1091,true⟩) 3698548516933845958462 3698550418947503952623 24119264555457 24119274405140 = true :=
  Parallel.done (i:=1603) mask leaf

end Psi094.Range32.Chunks.C1091
