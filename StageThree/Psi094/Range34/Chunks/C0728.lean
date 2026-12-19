import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0728
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5821693952
theorem step0 : Link 5821693952 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5821693952 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5821693952 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5821693952 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5821693952 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5821693952 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5821693952 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5821693952 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5821693952 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2776 (select marks 7) ⟨6401029568602455565917,6401032997377431562600,24722355405724,24722370055919,Data.p0728,true⟩) 6403328580638536622643 6403332010812216601871 24722751409585 24722766063876 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2776 ⟨6401029568602455565917,6401032997377431562600,24722355405724,24722370055919,Data.p0728,true⟩) 6403328580638536622643 6403332010812216601871 24722751409585 24722766063876 = true :=
  finish (i:=2776) mask leaf

end Psi094.Range34.Chunks.C0728
