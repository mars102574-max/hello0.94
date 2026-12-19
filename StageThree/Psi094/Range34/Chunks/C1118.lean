import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1118
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6639583232
theorem step0 : Link 6639583232 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6639583232 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6639583232 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6639583232 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6639583232 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6639583232 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6639583232 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6639583232 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6639583232 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3166 (select marks 7) ⟨7300325635201506160881,7300329638891913040397,24866893941525,24866910189160,Data.p1118,true⟩) 7302630215546919056418 7302634220774707496728 24867241171494 24867257423225 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3166 ⟨7300325635201506160881,7300329638891913040397,24866893941525,24866910189160,Data.p1118,true⟩) 7302630215546919056418 7302634220774707496728 24867241171494 24867257423225 = true :=
  finish (i:=3166) mask leaf

end Psi094.Range34.Chunks.C1118
