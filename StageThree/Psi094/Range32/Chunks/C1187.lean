import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1187
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3563061248
theorem step0 : Link 3563061248 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3563061248 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3563061248 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3563061248 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3563061248 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1699 (select marks 3) ⟨3917631768766280493911,3917633785727379131438,24182529496903,24182539735706,p1187,true⟩) 3919941025538225308319 3919943043913836293649 24183176456376 24183186699275 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1699 ⟨3917631768766280493911,3917633785727379131438,24182529496903,24182539735706,p1187,true⟩) 3919941025538225308319 3919943043913836293649 24183176456376 24183186699275 = true :=
  Parallel.done (i:=1699) mask leaf

end Psi094.Range32.Chunks.C1187
