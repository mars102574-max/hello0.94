import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1189
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3567255552
theorem step0 : Link 3567255552 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3567255552 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3567255552 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3567255552 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3567255552 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1701 (select marks 3) ⟨3922245289791927766600,3922247309329724306709,24183823035394,24183833282389,p1189,true⟩) 3924553859910317312704 3924555880738907265025 24184469234407 24184479485498 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1701 ⟨3922245289791927766600,3922247309329724306709,24183823035394,24183833282389,p1189,true⟩) 3924553859910317312704 3924555880738907265025 24184469234407 24184479485498 = true :=
  Parallel.done (i:=1701) mask leaf

end Psi094.Range32.Chunks.C1189
