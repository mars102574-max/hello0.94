import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0560
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5469372416
theorem step0 : Link 5469372416 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5469372416 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5469372416 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5469372416 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5469372416 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5469372416 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5469372416 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5469372416 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5469372416 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2608 (select marks 7) ⟨6013623268617766968920,6013626466278794591163,24653716172739,24653730134806,Data.p0560,true⟩) 6015929335321763918358 6015932534327531115229 24654137681334 24654151647497 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2608 ⟨6013623268617766968920,6013626466278794591163,24653716172739,24653730134806,Data.p0560,true⟩) 6015929335321763918358 6015932534327531115229 24654137681334 24654151647497 = true :=
  finish (i:=2608) mask leaf

end Psi094.Range34.Chunks.C0560
