import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0369
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5068816384
theorem step0 : Link 5068816384 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5068816384 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5068816384 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5068816384 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5068816384 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5068816384 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5068816384 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5068816384 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5068816384 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2417 (select marks 7) ⟨5573205882657955915431,5573208829365061731150,24570091592740,24570104772471,Data.p0369,true⟩) 5575503096912885002980 5575506044893962924715 24570546403775 24570559587602 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2417 ⟨5573205882657955915431,5573208829365061731150,24570091592740,24570104772471,Data.p0369,true⟩) 5575503096912885002980 5575506044893962924715 24570546403775 24570559587602 = true :=
  finish (i:=2417) mask leaf

end Psi094.Range34.Chunks.C0369
