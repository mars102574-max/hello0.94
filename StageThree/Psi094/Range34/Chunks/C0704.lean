import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0704
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5771362304
theorem step0 : Link 5771362304 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5771362304 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5771362304 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5771362304 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5771362304 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5771362304 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5771362304 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5771362304 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5771362304 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2752 (select marks 7) ⟨6345696724107039687726,6345700119321031070873,24712808271241,24712822823132,Data.p0704,true⟩) 6347998617221717767416 6348002013828011127851 24713207728023 24713222284010 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2752 ⟨6345696724107039687726,6345700119321031070873,24712808271241,24712822823132,Data.p0704,true⟩) 6347998617221717767416 6348002013828011127851 24713207728023 24713222284010 = true :=
  finish (i:=2752) mask leaf

end Psi094.Range34.Chunks.C0704
