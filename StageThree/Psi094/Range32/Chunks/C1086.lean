import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1086
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3351248896
theorem step0 : Link 3351248896 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3351248896 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3351248896 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3351248896 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3351248896 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1598 (select marks 3) ⟨3684720591466461487987,3684722486593550585590,24115143971499,24115153796606,p1086,true⟩) 3687026273199270108117 3687028169520375845634 24115831808790 24115841637993 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1598 ⟨3684720591466461487987,3684722486593550585590,24115143971499,24115153796606,p1086,true⟩) 3687026273199270108117 3687028169520375845634 24115831808790 24115841637993 = true :=
  Parallel.done (i:=1598) mask leaf

end Psi094.Range32.Chunks.C1086
