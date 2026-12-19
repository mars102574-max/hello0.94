import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2558
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9659482112
theorem step0 : Link 9659482112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9659482112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9659482112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9659482112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9659482112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9659482112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9659482112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9659482112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9659482112 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9659482112 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9659482112 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4606 (select marks 9) ⟨10620719396211033416464,10620725990368793360421,25279087145859,25279109291734,Data.p2558,true⟩) 10623034314253521367057 10623040910460800368296 25279325830316 25279347980287 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4606 ⟨10620719396211033416464,10620725990368793360421,25279087145859,25279109291734,Data.p2558,true⟩) 10623034314253521367057 10623040910460800368296 25279325830316 25279347980287 = true :=
  finish (i:=4606) mask leaf

end Psi094.Range34.Chunks.C2558
