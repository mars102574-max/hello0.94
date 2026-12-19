import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0402
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5138022400
theorem step0 : Link 5138022400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5138022400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5138022400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5138022400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5138022400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5138022400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5138022400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5138022400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5138022400 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2450 (select marks 7) ⟨5649301301379451566380,5649304290587316159675,24585001903597,24585015218496,Data.p0402,true⟩) 5651606080282294092695 5651609070779667581811 24585450589818 24585463908813 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2450 ⟨5649301301379451566380,5649304290587316159675,24585001903597,24585015218496,Data.p0402,true⟩) 5651606080282294092695 5651609070779667581811 24585450589818 24585463908813 = true :=
  finish (i:=2450) mask leaf

end Psi094.Range34.Chunks.C0402
