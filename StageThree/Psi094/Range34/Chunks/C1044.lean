import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1044
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6484393984
theorem step0 : Link 6484393984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6484393984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6484393984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6484393984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6484393984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6484393984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6484393984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6484393984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6484393984 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3092 (select marks 7) ⟨7129650648991670089879,7129654539065420405239,24840889763489,24840905708020,Data.p1044,true⟩) 7131948845192577218799 7131952736775254504127 24841245302339 24841261250966 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3092 ⟨7129650648991670089879,7129654539065420405239,24840889763489,24840905708020,Data.p1044,true⟩) 7131948845192577218799 7131952736775254504127 24841245302339 24841261250966 = true :=
  finish (i:=3092) mask leaf

end Psi094.Range34.Chunks.C1044
