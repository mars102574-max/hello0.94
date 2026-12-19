import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1042
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6480199680
theorem step0 : Link 6480199680 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6480199680 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6480199680 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6480199680 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6480199680 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6480199680 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6480199680 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6480199680 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6480199680 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3090 (select marks 7) ⟨7125029427898045581626,7125033314940943747953,24840178340695,24840194277034,Data.p1042,true⟩) 7127343108324915296285 7127346996884707077557 24840534109633 24840550050068 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3090 ⟨7125029427898045581626,7125033314940943747953,24840178340695,24840194277034,Data.p1042,true⟩) 7127343108324915296285 7127346996884707077557 24840534109633 24840550050068 = true :=
  finish (i:=3090) mask leaf

end Psi094.Range34.Chunks.C1042
