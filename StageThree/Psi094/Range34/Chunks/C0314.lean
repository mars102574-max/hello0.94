import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0314
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4953473024
theorem step0 : Link 4953473024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4953473024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4953473024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4953473024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4953473024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4953473024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4953473024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4953473024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4953473024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2362 (select marks 7) ⟨5446401284684886910041,5446404161543295448798,24544782747565,24544795702016,Data.p0314,true⟩) 5448707902518821190374 5448710780637531069129 24545248146856 24545261105403 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2362 ⟨5446401284684886910041,5446404161543295448798,24544782747565,24544795702016,Data.p0314,true⟩) 5448707902518821190374 5448710780637531069129 24545248146856 24545261105403 = true :=
  finish (i:=2362) mask leaf

end Psi094.Range34.Chunks.C0314
