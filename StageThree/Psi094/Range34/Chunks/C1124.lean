import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1124
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6652166144
theorem step0 : Link 6652166144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6652166144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6652166144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6652166144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6652166144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6652166144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6652166144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6652166144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6652166144 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3172 (select marks 7) ⟨7314157379757166959767,7314161392687681227877,24868975678377,24868991950588,Data.p1124,true⟩) 7316462948806121477403 7316466963278718223665 24869322251646 24869338527953 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3172 ⟨7314157379757166959767,7314161392687681227877,24868975678377,24868991950588,Data.p1124,true⟩) 7316462948806121477403 7316466963278718223665 24869322251646 24869338527953 = true :=
  finish (i:=3172) mask leaf

end Psi094.Range34.Chunks.C1124
