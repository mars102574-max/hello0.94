import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0444
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5226102784
theorem step0 : Link 5226102784 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5226102784 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5226102784 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5226102784 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5226102784 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5226102784 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5226102784 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5226102784 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5226102784 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2492 (select marks 7) ⟨5746152947828781427331,5746155991584427527953,24603690832640,24603704319571,Data.p0444,true⟩) 5748455972322828644011 5748459017381420595284 24604131958207 24604145449234 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2492 ⟨5746152947828781427331,5746155991584427527953,24603690832640,24603704319571,Data.p0444,true⟩) 5748455972322828644011 5748459017381420595284 24604131958207 24604145449234 = true :=
  finish (i:=2492) mask leaf

end Psi094.Range34.Chunks.C0444
