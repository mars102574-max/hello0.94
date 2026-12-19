import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0640
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5637144576
theorem step0 : Link 5637144576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5637144576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5637144576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5637144576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5637144576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5637144576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5637144576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5637144576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5637144576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2688 (select marks 7) ⟨6198108469387648030850,6198111775810483948557,24686936374963,24686950664710,Data.p0640,true⟩) 6200412458564335971696 6200415766358379770409 24687345340915 24687359634758 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2688 ⟨6198108469387648030850,6198111775810483948557,24686936374963,24686950664710,Data.p0640,true⟩) 6200412458564335971696 6200415766358379770409 24687345340915 24687359634758 = true :=
  finish (i:=2688) mask leaf

end Psi094.Range34.Chunks.C0640
