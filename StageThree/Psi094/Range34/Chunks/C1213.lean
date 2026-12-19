import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1213
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6838812672
theorem step0 : Link 6838812672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6838812672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6838812672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6838812672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6838812672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6838812672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6838812672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6838812672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6838812672 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6838812672 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6838812672 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3261 (select marks 9) ⟨7519377607622852186539,7519381759261758205474,24899400693467,24899417330222,Data.p1213,true⟩) 7521679659916054958351 7521683813124998076602 24899737809349 24899754450200 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3261 ⟨7519377607622852186539,7519381759261758205474,24899400693467,24899417330222,Data.p1213,true⟩) 7521679659916054958351 7521683813124998076602 24899737809349 24899754450200 = true :=
  finish (i:=3261) mask leaf

end Psi094.Range34.Chunks.C1213
