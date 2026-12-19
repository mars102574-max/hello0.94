import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0890
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6161432576
theorem step0 : Link 6161432576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6161432576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6161432576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6161432576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6161432576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6161432576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6161432576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6161432576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6161432576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2938 (select marks 7) ⟨6774585400827548179731,6774589061816352527538,24784717140716,24784732454463,Data.p0890,true⟩) 6776897225159115425045 6776900887611004289432 24785091312674 24785106630517 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2938 ⟨6774585400827548179731,6774589061816352527538,24784717140716,24784732454463,Data.p0890,true⟩) 6776897225159115425045 6776900887611004289432 24785091312674 24785106630517 = true :=
  finish (i:=2938) mask leaf

end Psi094.Range34.Chunks.C0890
