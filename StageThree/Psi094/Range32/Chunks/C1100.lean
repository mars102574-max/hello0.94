import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1100
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3380609024
theorem step0 : Link 3380609024 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3380609024 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3380609024 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3380609024 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3380609024 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1612 (select marks 3) ⟨3716987882805151173641,3716989794320364209360,24124734755026,24124744637477,p1100,true⟩) 3719287014395228864489 3719288927212767327023 24125416620369 24125426506916 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1612 ⟨3716987882805151173641,3716989794320364209360,24124734755026,24124744637477,p1100,true⟩) 3719287014395228864489 3719288927212767327023 24125416620369 24125426506916 = true :=
  Parallel.done (i:=1612) mask leaf

end Psi094.Range32.Chunks.C1100
