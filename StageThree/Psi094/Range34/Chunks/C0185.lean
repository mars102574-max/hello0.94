import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0185
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4682940416
theorem step0 : Link 4682940416 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4682940416 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4682940416 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4682940416 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4682940416 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2233 (select marks 3) ⟨5148950596319593490323,5148953313371255172087,24483031473597,24483043899664,Data.p0185,true⟩) 5151260263041183039869 5151262981310605280722 24483523753056 24483536183219 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2233 ⟨5148950596319593490323,5148953313371255172087,24483031473597,24483043899664,Data.p0185,true⟩) 5151260263041183039869 5151262981310605280722 24483523753056 24483536183219 = true :=
  finish (i:=2233) mask leaf
end Psi094.Range34.Chunks.C0185
