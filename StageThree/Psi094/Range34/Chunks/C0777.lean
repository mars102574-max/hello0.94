import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0777
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5924454400
theorem step0 : Link 5924454400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5924454400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5924454400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5924454400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5924454400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5924454400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5924454400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5924454400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5924454400 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2825 (select marks 7) ⟨6513993331011186520135,6513996829014350882041,24741593792571,24741608643470,Data.p0777,true⟩) 6516299389398102611264 6516302888821055665426 24741982928865 24741997783860 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2825 ⟨6513993331011186520135,6513996829014350882041,24741593792571,24741608643470,Data.p0777,true⟩) 6516299389398102611264 6516302888821055665426 24741982928865 24741997783860 = true :=
  finish (i:=2825) mask leaf

end Psi094.Range34.Chunks.C0777
