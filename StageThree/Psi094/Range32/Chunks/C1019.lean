import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1019
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3210739712
theorem step0 : Link 3210739712 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3210739712 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3210739712 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3210739712 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3210739712 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1531 (select marks 3) ⟨3530244634216992123791,3530246452385361242473,24068050142418,24068059693093,p1019,true⟩) 3532552168812545984263 3532553988119771736585 24068768071309 24068777626080 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1531 ⟨3530244634216992123791,3530246452385361242473,24068050142418,24068059693093,p1019,true⟩) 3532552168812545984263 3532553988119771736585 24068768071309 24068777626080 = true :=
  Parallel.done (i:=1531) mask leaf

end Psi094.Range32.Chunks.C1019
