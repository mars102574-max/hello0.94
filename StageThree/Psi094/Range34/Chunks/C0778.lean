import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0778
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5926551552
theorem step0 : Link 5926551552 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5926551552 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5926551552 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5926551552 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5926551552 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5926551552 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5926551552 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5926551552 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5926551552 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2826 (select marks 7) ⟨6516299389398102611264,6516302888821055665426,24741982928865,24741997783860,Data.p0778,true⟩) 6518610222138929600890 6518613722985207036106 24742371927482 24742386786573 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2826 ⟨6516299389398102611264,6516302888821055665426,24741982928865,24741997783860,Data.p0778,true⟩) 6518610222138929600890 6518613722985207036106 24742371927482 24742386786573 = true :=
  finish (i:=2826) mask leaf

end Psi094.Range34.Chunks.C0778
