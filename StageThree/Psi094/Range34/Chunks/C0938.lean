import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0938
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6262095872
theorem step0 : Link 6262095872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6262095872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6262095872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6262095872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6262095872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6262095872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6262095872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6262095872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6262095872 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2986 (select marks 7) ⟨6885267761926375521992,6885271493358971601147,24802535289922,24802550800277,Data.p0938,true⟩) 6887570458759181797366 6887574191665838282573 24802903448020 24802918962471 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2986 ⟨6885267761926375521992,6885271493358971601147,24802535289922,24802550800277,Data.p0938,true⟩) 6887570458759181797366 6887574191665838282573 24802903448020 24802918962471 = true :=
  finish (i:=2986) mask leaf

end Psi094.Range34.Chunks.C0938
