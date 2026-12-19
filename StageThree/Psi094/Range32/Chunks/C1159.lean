import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1159
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3504340992
theorem step0 : Link 3504340992 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3504340992 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3504340992 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3504340992 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3504340992 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1671 (select marks 3) ⟨3853053400634518132409,3853055382883927826278,24164258326498,24164268450613,p1159,true⟩) 3855364525813859311249 3855366509326204877342 24164916123504 24164926251715 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1671 ⟨3853053400634518132409,3853055382883927826278,24164258326498,24164268450613,p1159,true⟩) 3855364525813859311249 3855366509326204877342 24164916123504 24164926251715 = true :=
  Parallel.done (i:=1671) mask leaf

end Psi094.Range32.Chunks.C1159
