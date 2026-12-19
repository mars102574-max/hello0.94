import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1087
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3353346048
theorem step0 : Link 3353346048 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3353346048 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3353346048 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3353346048 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3353346048 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1599 (select marks 3) ⟨3687026273199270108117,3687028169520375845634,24115831808790,24115841637993,p1087,true⟩) 3689329416050954477081 3689331313565899902550 24116519216046 24116529049345 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1599 ⟨3687026273199270108117,3687028169520375845634,24115831808790,24115841637993,p1087,true⟩) 3689329416050954477081 3689331313565899902550 24116519216046 24116529049345 = true :=
  Parallel.done (i:=1599) mask leaf

end Psi094.Range32.Chunks.C1087
