import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1090
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6580862976
theorem step0 : Link 6580862976 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6580862976 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6580862976 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6580862976 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6580862976 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6580862976 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6580862976 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6580862976 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6580862976 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3138 (select marks 7) ⟨7235742713244803229143,7235746673701159924673,24857126712177,24857142845124,Data.p1090,true⟩) 7238047991840285128193 7238051953825610819144 24857477039969 24857493177012 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3138 ⟨7235742713244803229143,7235746673701159924673,24857126712177,24857142845124,Data.p1090,true⟩) 7238047991840285128193 7238051953825610819144 24857477039969 24857493177012 = true :=
  finish (i:=3138) mask leaf

end Psi094.Range34.Chunks.C1090
