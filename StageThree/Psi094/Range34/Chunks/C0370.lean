import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0370
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5070913536
theorem step0 : Link 5070913536 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5070913536 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5070913536 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5070913536 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5070913536 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5070913536 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5070913536 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5070913536 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5070913536 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2418 (select marks 7) ⟨5575503096912885002980,5575506044893962924715,24570546403775,24570559587602,Data.p0370,true⟩) 5577813535893744548808 5577816485156464086356 24571001026753 24571014214676 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2418 ⟨5575503096912885002980,5575506044893962924715,24570546403775,24570559587602,Data.p0370,true⟩) 5577813535893744548808 5577816485156464086356 24571001026753 24571014214676 = true :=
  finish (i:=2418) mask leaf

end Psi094.Range34.Chunks.C0370
