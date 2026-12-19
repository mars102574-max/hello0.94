import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0495
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5333057536
theorem step0 : Link 5333057536 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5333057536 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5333057536 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5333057536 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5333057536 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5333057536 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5333057536 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5333057536 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5333057536 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2543 (select marks 7) ⟨5863749506727662530428,5863752617589666611488,24625965586598,24625979282425,Data.p0495,true⟩) 5866049148814626276423 5866052260995266921251 24626397867056 24626411566979 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2543 ⟨5863749506727662530428,5863752617589666611488,24625965586598,24625979282425,Data.p0495,true⟩) 5866049148814626276423 5866052260995266921251 24626397867056 24626411566979 = true :=
  finish (i:=2543) mask leaf

end Psi094.Range34.Chunks.C0495
