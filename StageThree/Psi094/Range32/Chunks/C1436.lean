import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1436
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4085252096
theorem step0 : Link 4085252096 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4085252096 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4085252096 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4085252096 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4085252096 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1948 (select marks 3) ⟨4491768460943948446534,4491770811665338644260,24332901807173,24332913065880,p1436,true⟩) 4494077959803247629482 4494080311870503452614 24333466090950 24333477353753 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1948 ⟨4491768460943948446534,4491770811665338644260,24332901807173,24332913065880,p1436,true⟩) 4494077959803247629482 4494080311870503452614 24333466090950 24333477353753 = true :=
  Parallel.done (i:=1948) mask leaf

end Psi094.Range32.Chunks.C1436
