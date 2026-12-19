import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0802
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5976883200
theorem step0 : Link 5976883200 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5976883200 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5976883200 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5976883200 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5976883200 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5976883200 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5976883200 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5976883200 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5976883200 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2850 (select marks 7) ⟨6571644944111174551636,6571648477816782849276,24751281120014,24751296073313,Data.p0802,true⟩) 6573951806226663621572 6573955341361792030789 24751666843407 24751681800802 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2850 ⟨6571644944111174551636,6571648477816782849276,24751281120014,24751296073313,Data.p0802,true⟩) 6573951806226663621572 6573955341361792030789 24751666843407 24751681800802 = true :=
  finish (i:=2850) mask leaf

end Psi094.Range34.Chunks.C0802
