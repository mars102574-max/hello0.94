import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1052
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3279945728
theorem step0 : Link 3279945728 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3279945728 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3279945728 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3279945728 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3279945728 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1564 (select marks 3) ⟨3606317324773637811916,3606319180851275945075,24091497728560,24091507414403,p1052,true⟩) 3608622878500638107059 3608624735829282994525 24092200514096 24092210204035 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1564 ⟨3606317324773637811916,3606319180851275945075,24091497728560,24091507414403,p1052,true⟩) 3608622878500638107059 3608624735829282994525 24092200514096 24092210204035 = true :=
  Parallel.done (i:=1564) mask leaf

end Psi094.Range32.Chunks.C1052
