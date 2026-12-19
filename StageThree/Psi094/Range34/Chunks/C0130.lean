import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0130
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4567597056
theorem step0 : Link 4567597056 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4567597056 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4567597056 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4567597056 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4567597056 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2178 (select marks 3) ⟨5022125475383526231688,5022128125963840841861,24455610944631,24455623145418,Data.p0130,true⟩) 5024436566669011258395 5024439218449071263470 24456115652603 24456127857486 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2178 ⟨5022125475383526231688,5022128125963840841861,24455610944631,24455623145418,Data.p0130,true⟩) 5024436566669011258395 5024439218449071263470 24456115652603 24456127857486 = true :=
  finish (i:=2178) mask leaf
end Psi094.Range34.Chunks.C0130
