import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0974
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6337593344
theorem step0 : Link 6337593344 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6337593344 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6337593344 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6337593344 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6337593344 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6337593344 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6337593344 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6337593344 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6337593344 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3022 (select marks 7) ⟨6968289165250473130998,6968292950171948713668,24815711928373,24815727586184,Data.p0974,true⟩) 6970586000271832991113 6970589786676742340467 24816075701434 24816091363341 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3022 ⟨6968289165250473130998,6968292950171948713668,24815711928373,24815727586184,Data.p0974,true⟩) 6970586000271832991113 6970589786676742340467 24816075701434 24816091363341 = true :=
  finish (i:=3022) mask leaf

end Psi094.Range34.Chunks.C0974
