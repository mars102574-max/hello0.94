import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1182
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6773800960
theorem step0 : Link 6773800960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6773800960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6773800960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6773800960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6773800960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6773800960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6773800960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6773800960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6773800960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3230 (select marks 7) ⟨7447893873416677354891,7447897976474904916885,24888898500535,24888915010314,Data.p1182,true⟩) 7450193237558344241578 7450197342173885386554 24889238851419 24889255365294 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3230 ⟨7447893873416677354891,7447897976474904916885,24888898500535,24888915010314,Data.p1182,true⟩) 7450193237558344241578 7450197342173885386554 24889238851419 24889255365294 = true :=
  finish (i:=3230) mask leaf

end Psi094.Range34.Chunks.C1182
