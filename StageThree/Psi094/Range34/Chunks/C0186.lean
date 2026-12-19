import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0186
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4685037568
theorem step0 : Link 4685037568 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4685037568 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4685037568 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4685037568 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4685037568 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2234 (select marks 3) ⟨5151260263041183039869,5151262981310605280722,24483523753056,24483536183219,Data.p0186,true⟩) 5153561970022775498503 5153564689506112913113 24484015812205 24484028246464 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2234 ⟨5151260263041183039869,5151262981310605280722,24483523753056,24483536183219,Data.p0186,true⟩) 5153561970022775498503 5153564689506112913113 24484015812205 24484028246464 = true :=
  finish (i:=2234) mask leaf
end Psi094.Range34.Chunks.C0186
