import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1010
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6413090816
theorem step0 : Link 6413090816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6413090816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6413090816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6413090816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6413090816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6413090816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6413090816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6413090816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6413090816 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3058 (select marks 7) ⟨7051276202871146670824,7051280041595130640576,24828732522917,24828748328184,Data.p1010,true⟩) 7053578469931152650563 7053582310153456422584 24829092014165 24829107823528 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3058 ⟨7051276202871146670824,7051280041595130640576,24828732522917,24828748328184,Data.p1010,true⟩) 7053578469931152650563 7053582310153456422584 24829092014165 24829107823528 = true :=
  finish (i:=3058) mask leaf

end Psi094.Range34.Chunks.C1010
