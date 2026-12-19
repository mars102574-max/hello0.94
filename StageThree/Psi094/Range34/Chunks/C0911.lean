import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0911
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6205472768
theorem step0 : Link 6205472768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6205472768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6205472768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6205472768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6205472768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6205472768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6205472768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6205472768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6205472768 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2959 (select marks 7) ⟨6823020700170925789389,6823024391887169699467,24792548135177,24792563534940,Data.p0911,true⟩) 6825325965722584723377 6825329658905999364323 24792919652070 24792935055929 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2959 ⟨6823020700170925789389,6823024391887169699467,24792548135177,24792563534940,Data.p0911,true⟩) 6825325965722584723377 6825329658905999364323 24792919652070 24792935055929 = true :=
  finish (i:=2959) mask leaf

end Psi094.Range34.Chunks.C0911
