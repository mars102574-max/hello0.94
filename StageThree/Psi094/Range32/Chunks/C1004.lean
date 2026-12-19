import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1004
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3179282432
theorem step0 : Link 3179282432 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3179282432 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3179282432 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3179282432 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3179282432 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1516 (select marks 3) ⟨3495653501226183174208,3495655302485496604656,24057224573386,24057234062621,p1004,true⟩) 3497953695151967764088 3497955497535093974488 24057949603481 24057959096812 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1516 ⟨3495653501226183174208,3495655302485496604656,24057224573386,24057234062621,p1004,true⟩) 3497953695151967764088 3497955497535093974488 24057949603481 24057959096812 = true :=
  Parallel.done (i:=1516) mask leaf

end Psi094.Range32.Chunks.C1004
