import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1188
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3565158400
theorem step0 : Link 3565158400 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3565158400 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3565158400 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3565158400 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3565158400 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1700 (select marks 3) ⟨3919941025538225308319,3919943043913836293649,24183176456376,24183186699275,p1188,true⟩) 3922245289791927766600 3922247309329724306709 24183823035394 24183833282389 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1700 ⟨3919941025538225308319,3919943043913836293649,24183176456376,24183186699275,p1188,true⟩) 3922245289791927766600 3922247309329724306709 24183823035394 24183833282389 = true :=
  Parallel.done (i:=1700) mask leaf

end Psi094.Range32.Chunks.C1188
