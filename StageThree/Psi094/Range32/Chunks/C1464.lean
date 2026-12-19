import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1464
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4143972352
theorem step0 : Link 4143972352 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4143972352 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4143972352 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4143972352 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4143972352 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1976 (select marks 3) ⟨4556341520118291976786,4556343910204945730398,24348593303186,24348604676581,p1464,true⟩) 4558651046892761565614 4558653438348038956756 24349149593023 24349160970514 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1976 ⟨4556341520118291976786,4556343910204945730398,24348593303186,24348604676581,p1464,true⟩) 4558651046892761565614 4558653438348038956756 24349149593023 24349160970514 = true :=
  Parallel.done (i:=1976) mask leaf

end Psi094.Range32.Chunks.C1464
