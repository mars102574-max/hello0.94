import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1085
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3349151744
theorem step0 : Link 3349151744 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3349151744 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3349151744 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3349151744 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3349151744 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1597 (select marks 3) ⟨3682411056864810342177,3682412950891925844510,24114455703636,24114465524647,p1085,true⟩) 3684720591466461487987 3684722486593550585590 24115143971499 24115153796606 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1597 ⟨3682411056864810342177,3682412950891925844510,24114455703636,24114465524647,p1085,true⟩) 3684720591466461487987 3684722486593550585590 24115143971499 24115153796606 = true :=
  Parallel.done (i:=1597) mask leaf

end Psi094.Range32.Chunks.C1085
