import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0365
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5060427776
theorem step0 : Link 5060427776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5060427776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5060427776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5060427776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5060427776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5060427776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5060427776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5060427776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5060427776 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2413 (select marks 7) ⟨5563984835524053700086,5563987777120830718376,24568270464919,24568283628266,Data.p0365,true⟩) 5566284692634320452667 5566287635505172167141 24568726029741 24568739197184 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2413 ⟨5563984835524053700086,5563987777120830718376,24568270464919,24568283628266,Data.p0365,true⟩) 5566284692634320452667 5566287635505172167141 24568726029741 24568739197184 = true :=
  finish (i:=2413) mask leaf

end Psi094.Range34.Chunks.C0365
