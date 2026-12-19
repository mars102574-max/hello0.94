import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0926
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6236930048
theorem step0 : Link 6236930048 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6236930048 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6236930048 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6236930048 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6236930048 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6236930048 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6236930048 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6236930048 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6236930048 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2974 (select marks 7) ⟨6857606038960804017215,6857609752713631467888,24798107750332,24798123211535,Data.p0926,true⟩) 6859912701716011922327 6859916416941719104180 24798477393702 24798492859001 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2974 ⟨6857606038960804017215,6857609752713631467888,24798107750332,24798123211535,Data.p0926,true⟩) 6859912701716011922327 6859916416941719104180 24798477393702 24798492859001 = true :=
  finish (i:=2974) mask leaf

end Psi094.Range34.Chunks.C0926
