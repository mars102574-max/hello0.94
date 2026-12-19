import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1034
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3242196992
theorem step0 : Link 3242196992 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3242196992 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3242196992 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3242196992 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3242196992 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1546 (select marks 3) ⟨3564815181006353751712,3564817016245220385005,24078770162740,24078779774855,p1034,true⟩) 3567126066677802305205 3567127903150534398116 24079481128180 24079490744391 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1546 ⟨3564815181006353751712,3564817016245220385005,24078770162740,24078779774855,p1034,true⟩) 3567126066677802305205 3567127903150534398116 24079481128180 24079490744391 = true :=
  Parallel.done (i:=1546) mask leaf

end Psi094.Range32.Chunks.C1034
