import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1158
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3502243840
theorem step0 : Link 3502243840 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3502243840 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3502243840 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3502243840 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3502243840 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1670 (select marks 3) ⟨3850745769649705268126,3850747750638696415721,24163600135713,24163610255732,p1158,true⟩) 3853053400634518132409 3853055382883927826278 24164258326498 24164268450613 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1670 ⟨3850745769649705268126,3850747750638696415721,24163600135713,24163610255732,p1158,true⟩) 3853053400634518132409 3853055382883927826278 24164258326498 24164268450613 = true :=
  Parallel.done (i:=1670) mask leaf

end Psi094.Range32.Chunks.C1158
