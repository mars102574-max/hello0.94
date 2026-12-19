import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0057
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4414504960
theorem step0 : Link 4414504960 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4414504960 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4414504960 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4414504960 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4414504960 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2105 (select marks 3) ⟨4853812053374779722064,4853814617456910785275,24418127059221,24418138961000,Data.p0057,true⟩) 4856112338681467272965 4856114903933002151910 24418649266066 24418661171941 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2105 ⟨4853812053374779722064,4853814617456910785275,24418127059221,24418138961000,Data.p0057,true⟩) 4856112338681467272965 4856114903933002151910 24418649266066 24418661171941 = true :=
  finish (i:=2105) mask leaf
end Psi094.Range34.Chunks.C0057
