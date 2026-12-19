import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1294
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7008681984
theorem step0 : Link 7008681984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7008681984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7008681984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7008681984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7008681984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7008681984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7008681984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7008681984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7008681984 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7008681984 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7008681984 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3342 (select marks 9) ⟨7706122215481374988276,7706126496092238628330,24926377594321,24926394562852,Data.p1294,true⟩) 7708427808459659725304 7708432090671559151791 24926706540693 24926723513320 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3342 ⟨7706122215481374988276,7706126496092238628330,24926377594321,24926394562852,Data.p1294,true⟩) 7708427808459659725304 7708432090671559151791 24926706540693 24926723513320 = true :=
  finish (i:=3342) mask leaf

end Psi094.Range34.Chunks.C1294
