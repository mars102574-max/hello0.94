import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1952
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8388608000
theorem step0 : Link 8388608000 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8388608000 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8388608000 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8388608000 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8388608000 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8388608000 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8388608000 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8388608000 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8388608000 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8388608000 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8388608000 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4000 (select marks 9) ⟨9223390930316624980335,9223396344812921600228,25123985587683,25124005251382,Data.p1952,true⟩) 9225698744304663388743 9225704160638898370041 25124260428709 25124280096504 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4000 ⟨9223390930316624980335,9223396344812921600228,25123985587683,25124005251382,Data.p1952,true⟩) 9225698744304663388743 9225704160638898370041 25124260428709 25124280096504 = true :=
  finish (i:=4000) mask leaf

end Psi094.Range34.Chunks.C1952
