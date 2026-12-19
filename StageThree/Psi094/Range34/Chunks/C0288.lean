import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0288
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4898947072
theorem step0 : Link 4898947072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4898947072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4898947072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4898947072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4898947072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4898947072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4898947072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4898947072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4898947072 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2336 (select marks 7) ⟨5386453553365953455780,5386456397538270358577,24532612699139,24532625547094,Data.p0288,true⟩) 5388756537663422245029 5388759383085151455408 24533083277309 24533096129360 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2336 ⟨5386453553365953455780,5386456397538270358577,24532612699139,24532625547094,Data.p0288,true⟩) 5388756537663422245029 5388759383085151455408 24533083277309 24533096129360 = true :=
  finish (i:=2336) mask leaf

end Psi094.Range34.Chunks.C0288
