import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0946
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6278873088
theorem step0 : Link 6278873088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6278873088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6278873088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6278873088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6278873088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6278873088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6278873088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6278873088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6278873088 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2994 (select marks 7) ⟨6903712282460759855995,6903716025711840352778,24805477108807,24805492651930,Data.p0946,true⟩) 6906025298677714429483 6906029043412265018900 24805844283343 24805859830562 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2994 ⟨6903712282460759855995,6903716025711840352778,24805477108807,24805492651930,Data.p0946,true⟩) 6906025298677714429483 6906029043412265018900 24805844283343 24805859830562 = true :=
  finish (i:=2994) mask leaf

end Psi094.Range34.Chunks.C0946
