import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0591
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5534384128
theorem step0 : Link 5534384128 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5534384128 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5534384128 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5534384128 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5534384128 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5534384128 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5534384128 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5534384128 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5534384128 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2639 (select marks 7) ⟨6085083158460373718697,6085086397953467735338,24666708379810,24666722468853,Data.p0591,true⟩) 6087385519113547337209 6087388759959845261407 24667124937902 24667139031041 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2639 ⟨6085083158460373718697,6085086397953467735338,24666708379810,24666722468853,Data.p0591,true⟩) 6087385519113547337209 6087388759959845261407 24667124937902 24667139031041 = true :=
  finish (i:=2639) mask leaf

end Psi094.Range34.Chunks.C0591
