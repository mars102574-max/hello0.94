import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0649
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5656018944
theorem step0 : Link 5656018944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5656018944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5656018944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5656018944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5656018944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5656018944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5656018944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5656018944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5656018944 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2697 (select marks 7) ⟨6218857199139976271013,6218860517923792243300,24690611603792,24690625930403,Data.p0649,true⟩) 6221169185371072435337 6221172505534230673876 24691019205251 24691033535958 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2697 ⟨6218857199139976271013,6218860517923792243300,24690611603792,24690625930403,Data.p0649,true⟩) 6221169185371072435337 6221172505534230673876 24691019205251 24691033535958 = true :=
  finish (i:=2697) mask leaf

end Psi094.Range34.Chunks.C0649
