import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1018
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3208642560
theorem step0 : Link 3208642560 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3208642560 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3208642560 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3208642560 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3208642560 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1530 (select marks 3) ⟨3527941067497980035038,3527942884529892764040,24067331744442,24067341291021,p1018,true⟩) 3530244634216992123791 3530246452385361242473 24068050142418 24068059693093 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1530 ⟨3527941067497980035038,3527942884529892764040,24067331744442,24067341291021,p1018,true⟩) 3530244634216992123791 3530246452385361242473 24068050142418 24068059693093 = true :=
  Parallel.done (i:=1530) mask leaf

end Psi094.Range32.Chunks.C1018
