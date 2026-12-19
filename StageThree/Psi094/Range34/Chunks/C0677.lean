import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0677
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5714739200
theorem step0 : Link 5714739200 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5714739200 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5714739200 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5714739200 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5714739200 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5714739200 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5714739200 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5714739200 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5714739200 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2725 (select marks 7) ⟨6283441490727428753625,6283444848335808060902,24701967712377,24701982153676,Data.p0677,true⟩) 6285745783183400248563 6285749142175848188232 24702371126376 24702385571771 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2725 ⟨6283441490727428753625,6283444848335808060902,24701967712377,24701982153676,Data.p0677,true⟩) 6285745783183400248563 6285749142175848188232 24702371126376 24702385571771 = true :=
  finish (i:=2725) mask leaf

end Psi094.Range34.Chunks.C0677
