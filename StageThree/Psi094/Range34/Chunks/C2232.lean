import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2232
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8975810560
theorem step0 : Link 8975810560 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8975810560 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8975810560 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8975810560 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8975810560 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8975810560 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8975810560 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8975810560 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8975810560 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8975810560 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8975810560 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4280 (select marks 9) ⟨9868994472825424679917,9869000415941608102749,25198376350433,25198397161012,Data.p2232,true⟩) 9871302088893995297054 9871308033949957819123 25198633213135 25198654027810 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4280 ⟨9868994472825424679917,9869000415941608102749,25198376350433,25198397161012,Data.p2232,true⟩) 9871302088893995297054 9871308033949957819123 25198633213135 25198654027810 = true :=
  finish (i:=4280) mask leaf

end Psi094.Range34.Chunks.C2232
