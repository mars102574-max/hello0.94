import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1489
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7417626624
theorem step0 : Link 7417626624 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7417626624 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7417626624 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7417626624 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7417626624 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7417626624 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7417626624 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7417626624 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7417626624 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7417626624 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7417626624 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3537 (select marks 9) ⟨8155767508777529594680,8155772108865406069802,24988729836678,24988747603929,Data.p1489,true⟩) 8158081929336136158597 8158086531103228666177 24989040650170 24989058421517 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3537 ⟨8155767508777529594680,8155772108865406069802,24988729836678,24988747603929,Data.p1489,true⟩) 8158081929336136158597 8158086531103228666177 24989040650170 24989058421517 = true :=
  finish (i:=3537) mask leaf

end Psi094.Range34.Chunks.C1489
