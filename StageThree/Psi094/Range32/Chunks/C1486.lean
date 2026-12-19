import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1486
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4190109696
theorem step0 : Link 4190109696 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4190109696 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4190109696 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4190109696 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4190109696 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1998 (select marks 3) ⟨4607053685102933426627,4607056107214331610568,24360767131547,24360778595054,p1486,true⟩) 4609356692618201304415 4609359116113643134803 24361317297574 24361328765177 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1998 ⟨4607053685102933426627,4607056107214331610568,24360767131547,24360778595054,p1486,true⟩) 4609356692618201304415 4609359116113643134803 24361317297574 24361328765177 = true :=
  Parallel.done (i:=1998) mask leaf

end Psi094.Range32.Chunks.C1486
