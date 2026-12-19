import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0352
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5033164800
theorem step0 : Link 5033164800 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5033164800 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5033164800 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5033164800 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5033164800 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5033164800 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5033164800 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5033164800 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5033164800 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2400 (select marks 7) ⟨5534027349385191553308,5534030274417431306446,24562330881005,24562343991104,Data.p0352,true⟩) 5536331501660098567051 5536334427964333802556 24562788912976 24562802027171 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2400 ⟨5534027349385191553308,5534030274417431306446,24562330881005,24562343991104,Data.p0352,true⟩) 5536331501660098567051 5536334427964333802556 24562788912976 24562802027171 = true :=
  finish (i:=2400) mask leaf

end Psi094.Range34.Chunks.C0352
