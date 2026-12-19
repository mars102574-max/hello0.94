import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0480
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5301600256
theorem step0 : Link 5301600256 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5301600256 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5301600256 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5301600256 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5301600256 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5301600256 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5301600256 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5301600256 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5301600256 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2528 (select marks 7) ⟨5829172815392257990684,5829175906401053525952,24619460901788,24619474536175,Data.p0480,true⟩) 5831484258469886894878 5831487350798891574173 24619895746708 24619909385191 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2528 ⟨5829172815392257990684,5829175906401053525952,24619460901788,24619474536175,Data.p0480,true⟩) 5831484258469886894878 5831487350798891574173 24619895746708 24619909385191 = true :=
  finish (i:=2528) mask leaf

end Psi094.Range34.Chunks.C0480
