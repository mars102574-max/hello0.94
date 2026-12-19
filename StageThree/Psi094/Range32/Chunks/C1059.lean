import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1059
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3294625792
theorem step0 : Link 3294625792 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3294625792 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3294625792 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3294625792 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3294625792 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1571 (select marks 3) ⟨3622457667500610419653,3622459531676364166294,24096407820085,24096417534600,p1059,true⟩) 3624762895872441416387 3624764761131048424553 24097107475181 24097117193792 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1571 ⟨3622457667500610419653,3622459531676364166294,24096407820085,24096417534600,p1059,true⟩) 3624762895872441416387 3624764761131048424553 24097107475181 24097117193792 = true :=
  Parallel.done (i:=1571) mask leaf

end Psi094.Range32.Chunks.C1059
