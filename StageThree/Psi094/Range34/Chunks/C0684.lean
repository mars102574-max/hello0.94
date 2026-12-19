import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0684
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5729419264
theorem step0 : Link 5729419264 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5729419264 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5729419264 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5729419264 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5729419264 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5729419264 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5729419264 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5729419264 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5729419264 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2732 (select marks 7) ⟨6299580957081174176914,6299584324478061743608,24704788506989,24704802976960,Data.p0684,true⟩) 6301886019082944528248 6301889387866937803442 24705190887533 24705205361600 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2732 ⟨6299580957081174176914,6299584324478061743608,24704788506989,24704802976960,Data.p0684,true⟩) 6301886019082944528248 6301889387866937803442 24705190887533 24705205361600 = true :=
  finish (i:=2732) mask leaf

end Psi094.Range34.Chunks.C0684
