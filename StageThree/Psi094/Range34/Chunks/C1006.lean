import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1006
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6404702208
theorem step0 : Link 6404702208 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6404702208 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6404702208 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6404702208 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6404702208 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6404702208 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6404702208 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6404702208 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6404702208 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3054 (select marks 7) ⟨7042051329742587825938,7042055162463985787699,24827293381377,24827309170260,Data.p1006,true⟩) 7044353618579128918099 7044357452798092508075 24827653343399 24827669136378 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3054 ⟨7042051329742587825938,7042055162463985787699,24827293381377,24827309170260,Data.p1006,true⟩) 7044353618579128918099 7044357452798092508075 24827653343399 24827669136378 = true :=
  finish (i:=3054) mask leaf

end Psi094.Range34.Chunks.C1006
