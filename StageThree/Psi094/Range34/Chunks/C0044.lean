import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0044
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4387241984
theorem step0 : Link 4387241984 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4387241984 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4387241984 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4387241984 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4387241984 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2092 (select marks 3) ⟨4823834322394071180878,4823836871267062578004,24411315703321,24411327551852,Data.p0044,true⟩) 4826136346369676995231 4826138896408566505477 24411841154478 24411853007105 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2092 ⟨4823834322394071180878,4823836871267062578004,24411315703321,24411327551852,Data.p0044,true⟩) 4826136346369676995231 4826138896408566505477 24411841154478 24411853007105 = true :=
  finish (i:=2092) mask leaf
end Psi094.Range34.Chunks.C0044
