import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0695
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5752487936
theorem step0 : Link 5752487936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5752487936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5752487936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5752487936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5752487936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5752487936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5752487936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5752487936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5752487936 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2743 (select marks 7) ⟨6324945976734230513288,6324949359414447097324,24709206614483,24709221129510,Data.p0695,true⟩) 6327259407276168245046 6327262791352357144126 24709607381684 24709621900807 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2743 ⟨6324945976734230513288,6324949359414447097324,24709206614483,24709221129510,Data.p0695,true⟩) 6327259407276168245046 6327262791352357144126 24709607381684 24709621900807 = true :=
  finish (i:=2743) mask leaf

end Psi094.Range34.Chunks.C0695
