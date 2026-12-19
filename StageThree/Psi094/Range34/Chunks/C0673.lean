import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0673
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5706350592
theorem step0 : Link 5706350592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5706350592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5706350592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5706350592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5706350592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5706350592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5706350592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5706350592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5706350592 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2721 (select marks 7) ⟨6274217353111200374992,6274220705096998841234,24700352574585,24700366999500,Data.p0673,true⟩) 6276524640085053053242 6276527993540342680477 24700756581519 24700771010530 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2721 ⟨6274217353111200374992,6274220705096998841234,24700352574585,24700366999500,Data.p0673,true⟩) 6276524640085053053242 6276527993540342680477 24700756581519 24700771010530 = true :=
  finish (i:=2721) mask leaf

end Psi094.Range34.Chunks.C0673
