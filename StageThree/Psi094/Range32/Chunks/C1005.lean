import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1005
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3181379584
theorem step0 : Link 3181379584 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3181379584 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3181379584 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3181379584 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3181379584 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1517 (select marks 3) ⟨3497953695151967764088,3497955497535093974488,24057949603481,24057959096812,p1005,true⟩) 3500256889498549834853 3500258692942990702722 24058674155796 24058683653223 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1517 ⟨3497953695151967764088,3497955497535093974488,24057949603481,24057959096812,p1005,true⟩) 3500256889498549834853 3500258692942990702722 24058674155796 24058683653223 = true :=
  Parallel.done (i:=1517) mask leaf

end Psi094.Range32.Chunks.C1005
