import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0058
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4416602112
theorem step0 : Link 4416602112 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4416602112 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4416602112 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4416602112 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4416602112 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2106 (select marks 3) ⟨4856112338681467272965,4856114903933002151910,24418649266066,24418661171941,Data.p0058,true⟩) 4858419998930101888492 4858422565355129569532 24419171225010 24419183134981 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2106 ⟨4856112338681467272965,4856114903933002151910,24418649266066,24418661171941,Data.p0058,true⟩) 4858419998930101888492 4858422565355129569532 24419171225010 24419183134981 = true :=
  finish (i:=2106) mask leaf
end Psi094.Range34.Chunks.C0058
