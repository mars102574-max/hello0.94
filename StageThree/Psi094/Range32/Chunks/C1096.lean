import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1096
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3372220416
theorem step0 : Link 3372220416 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3372220416 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3372220416 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3372220416 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3372220416 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1608 (select marks 3) ⟨3707768637297896328309,3707770544126427582479,24122003057126,24122012923193,p1096,true⟩) 3710077380714919985372 3710079288816529667415 24122686618132 24122696488295 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1608 ⟨3707768637297896328309,3707770544126427582479,24122003057126,24122012923193,p1096,true⟩) 3710077380714919985372 3710079288816529667415 24122686618132 24122696488295 = true :=
  Parallel.done (i:=1608) mask leaf

end Psi094.Range32.Chunks.C1096
