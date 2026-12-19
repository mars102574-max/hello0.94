import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1037
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3248488448
theorem step0 : Link 3248488448 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3248488448 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3248488448 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3248488448 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3248488448 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1549 (select marks 3) ⟨3571740393187328706304,3571742231975176814546,24080901681360,24080911305763,p1037,true⟩) 3574040646794513162762 3574042486650262667494 24081611270291 24081620898790 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1549 ⟨3571740393187328706304,3571742231975176814546,24080901681360,24080911305763,p1037,true⟩) 3574040646794513162762 3574042486650262667494 24081611270291 24081620898790 = true :=
  Parallel.done (i:=1549) mask leaf

end Psi094.Range32.Chunks.C1037
