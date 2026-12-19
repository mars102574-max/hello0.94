import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0676
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5712642048
theorem step0 : Link 5712642048 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5712642048 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5712642048 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5712642048 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5712642048 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5712642048 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5712642048 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5712642048 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5712642048 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2724 (select marks 7) ⟨6281137742276166772990,6281141098501005516305,24701564150306,24701578587509,Data.p0676,true⟩) 6283441490727428753625 6283444848335808060902 24701967712377 24701982153676 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2724 ⟨6281137742276166772990,6281141098501005516305,24701564150306,24701578587509,Data.p0676,true⟩) 6283441490727428753625 6283444848335808060902 24701967712377 24701982153676 = true :=
  finish (i:=2724) mask leaf

end Psi094.Range34.Chunks.C0676
