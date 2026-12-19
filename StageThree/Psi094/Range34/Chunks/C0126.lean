import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0126
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4559208448
theorem step0 : Link 4559208448 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4559208448 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4559208448 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4559208448 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4559208448 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2174 (select marks 3) ⟨5012897825314180912249,5012900471107618077117,24453589792770,24453601977173,Data.p0126,true⟩) 5015198503930010632093 5015201150916417947560 24454095429159 24454107617658 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2174 ⟨5012897825314180912249,5012900471107618077117,24453589792770,24453601977173,Data.p0126,true⟩) 5015198503930010632093 5015201150916417947560 24454095429159 24454107617658 = true :=
  finish (i:=2174) mask leaf
end Psi094.Range34.Chunks.C0126
