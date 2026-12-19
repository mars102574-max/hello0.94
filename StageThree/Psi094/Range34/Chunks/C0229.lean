import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0229
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4775215104
theorem step0 : Link 4775215104 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4775215104 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4775215104 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4775215104 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4775215104 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2277 (select marks 3) ⟨5250415640230247381277,5250418411103829291912,24504485931745,24504498538036,Data.p0229,true⟩) 5252715641656653714397 5252718413757894474706 24504968700593 24504981310980 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2277 ⟨5250415640230247381277,5250418411103829291912,24504485931745,24504498538036,Data.p0229,true⟩) 5252715641656653714397 5252718413757894474706 24504968700593 24504981310980 = true :=
  finish (i:=2277) mask leaf
end Psi094.Range34.Chunks.C0229
