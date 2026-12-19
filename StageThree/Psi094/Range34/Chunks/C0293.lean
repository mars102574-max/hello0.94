import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0293
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4909432832
theorem step0 : Link 4909432832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4909432832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4909432832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4909432832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4909432832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4909432832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4909432832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4909432832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4909432832 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2341 (select marks 7) ⟨5397984773615326961468,5397987624098875875859,24534963578528,24534976446963,Data.p0293,true⟩) 5400280691611166290680 5400283543342001200212 24535433151827 24535446024358 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2341 ⟨5397984773615326961468,5397987624098875875859,24534963578528,24534976446963,Data.p0293,true⟩) 5400280691611166290680 5400283543342001200212 24535433151827 24535446024358 = true :=
  finish (i:=2341) mask leaf

end Psi094.Range34.Chunks.C0293
