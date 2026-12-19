import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0519
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5383389184
theorem step0 : Link 5383389184 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5383389184 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5383389184 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5383389184 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5383389184 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5383389184 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5383389184 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5383389184 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5383389184 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2567 (select marks 7) ⟨5919093801230913691403,5919096943922281430767,24636293696646,24636307490777,Data.p0519,true⟩) 5921397203819147965346 5921400347839545806522 24636721936290 24636735734517 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2567 ⟨5919093801230913691403,5919096943922281430767,24636293696646,24636307490777,Data.p0519,true⟩) 5921397203819147965346 5921400347839545806522 24636721936290 24636735734517 = true :=
  finish (i:=2567) mask leaf

end Psi094.Range34.Chunks.C0519
