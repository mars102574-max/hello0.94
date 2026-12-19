import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0418
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5171576832
theorem step0 : Link 5171576832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5171576832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5171576832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5171576832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5171576832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5171576832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5171576832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5171576832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5171576832 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2466 (select marks 7) ⟨5686196950747664847315,5686199960639811370659,24592159003260,24592172383695,Data.p0418,true⟩) 5688505154809927224054 5688508165999010770357 24592604778876 24592618163407 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2466 ⟨5686196950747664847315,5686199960639811370659,24592159003260,24592172383695,Data.p0418,true⟩) 5688505154809927224054 5688508165999010770357 24592604778876 24592618163407 = true :=
  finish (i:=2466) mask leaf

end Psi094.Range34.Chunks.C0418
