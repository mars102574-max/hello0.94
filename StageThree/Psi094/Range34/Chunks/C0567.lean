import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0567
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5484052480
theorem step0 : Link 5484052480 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5484052480 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5484052480 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5484052480 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5484052480 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5484052480 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5484052480 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5484052480 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5484052480 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2615 (select marks 7) ⟨6029756539409369616727,6029759746485534444679,24656663345120,24656677335859,Data.p0567,true⟩) 6032064595347350370936 6032067803771766428415 24657083725602 24657097720437 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2615 ⟨6029756539409369616727,6029759746485534444679,24656663345120,24656677335859,Data.p0567,true⟩) 6032064595347350370936 6032067803771766428415 24657083725602 24657097720437 = true :=
  finish (i:=2615) mask leaf

end Psi094.Range34.Chunks.C0567
