import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1035
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3244294144
theorem step0 : Link 3244294144 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3244294144 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3244294144 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3244294144 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3244294144 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1547 (select marks 3) ⟨3567126066677802305205,3567127903150534398116,24079481128180,24079490744391,p1035,true⟩) 3569430832036866859920 3569432669578306231364 24080191634190 24080201254497 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1547 ⟨3567126066677802305205,3567127903150534398116,24079481128180,24079490744391,p1035,true⟩) 3569430832036866859920 3569432669578306231364 24080191634190 24080201254497 = true :=
  Parallel.done (i:=1547) mask leaf

end Psi094.Range32.Chunks.C1035
