import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0693
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5748293632
theorem step0 : Link 5748293632 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5748293632 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5748293632 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5748293632 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5748293632 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5748293632 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5748293632 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5748293632 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5748293632 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2741 (select marks 7) ⟨6320342701627755610871,6320346081531298836556,24708404641573,24708419148408,Data.p0693,true⟩) 6322645580663979150672 6322648961956434672829 24708805701150 24708820212081 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2741 ⟨6320342701627755610871,6320346081531298836556,24708404641573,24708419148408,Data.p0693,true⟩) 6322645580663979150672 6322648961956434672829 24708805701150 24708820212081 = true :=
  finish (i:=2741) mask leaf

end Psi094.Range34.Chunks.C0693
