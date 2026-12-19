import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1361
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3927965696
theorem step0 : Link 3927965696 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3927965696 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3927965696 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3927965696 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3927965696 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1873 (select marks 3) ⟨4318847974720975245976,4318850217565587613516,24289733202560,24289744154067,p1361,true⟩) 4321156571527680035298 4321158815849792066760 24290320075870 24290331031473 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1873 ⟨4318847974720975245976,4318850217565587613516,24289733202560,24289744154067,p1361,true⟩) 4321156571527680035298 4321158815849792066760 24290320075870 24290331031473 = true :=
  Parallel.done (i:=1873) mask leaf

end Psi094.Range32.Chunks.C1361
