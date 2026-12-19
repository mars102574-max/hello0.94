import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1137
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6679429120
theorem step0 : Link 6679429120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6679429120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6679429120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6679429120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6679429120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6679429120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6679429120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6679429120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6679429120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3185 (select marks 7) ⟨7344125838939620747871,7344129871932345385727,24873472632125,24873488957584,Data.p1137,true⟩) 7346438677483408923143 7346442712026682250207 24873817791018 24873834120573 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3185 ⟨7344125838939620747871,7344129871932345385727,24873472632125,24873488957584,Data.p1137,true⟩) 7346438677483408923143 7346442712026682250207 24873817791018 24873834120573 = true :=
  finish (i:=3185) mask leaf

end Psi094.Range34.Chunks.C1137
