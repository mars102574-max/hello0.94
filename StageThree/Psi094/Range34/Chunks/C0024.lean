import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0024
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4345298944
theorem step0 : Link 4345298944 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4345298944 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4345298944 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4345298944 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4345298944 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2072 (select marks 3) ⟨4777700532174496285591,4777703057718124951037,24400753599483,24400765366094,Data.p0024,true⟩) 4780001633597700185151 4780004160299993570535 24401284121366 24401295892073 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2072 ⟨4777700532174496285591,4777703057718124951037,24400753599483,24400765366094,Data.p0024,true⟩) 4780001633597700185151 4780004160299993570535 24401284121366 24401295892073 = true :=
  finish (i:=2072) mask leaf
end Psi094.Range34.Chunks.C0024
