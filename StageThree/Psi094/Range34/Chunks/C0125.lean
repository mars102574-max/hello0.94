import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0125
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4557111296
theorem step0 : Link 4557111296 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4557111296 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4557111296 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4557111296 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4557111296 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2173 (select marks 3) ⟨5010592401390363895261,5010595045988697847101,24453083923738,24453096104045,Data.p0125,true⟩) 5012897825314180912249 5012900471107618077117 24453589792770 24453601977173 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2173 ⟨5010592401390363895261,5010595045988697847101,24453083923738,24453096104045,Data.p0125,true⟩) 5012897825314180912249 5012900471107618077117 24453589792770 24453601977173 = true :=
  finish (i:=2173) mask leaf
end Psi094.Range34.Chunks.C0125
