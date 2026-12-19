import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1219
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3630170112
theorem step0 : Link 3630170112 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3630170112 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3630170112 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3630170112 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3630170112 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1731 (select marks 3) ⟨3991417572612478186047,3991419628928456856319,24203045684945,24203056054820,p1219,true⟩) 3993725351029238770468 3993727408801618620758 24203680687855 24203691061826 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1731 ⟨3991417572612478186047,3991419628928456856319,24203045684945,24203056054820,p1219,true⟩) 3993725351029238770468 3993727408801618620758 24203680687855 24203691061826 = true :=
  Parallel.done (i:=1731) mask leaf

end Psi094.Range32.Chunks.C1219
