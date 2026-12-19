import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0124
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4555014144
theorem step0 : Link 4555014144 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4555014144 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4555014144 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4555014144 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4555014144 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2172 (select marks 3) ⟨5008280704127459452689,5008283347527785305602,24452577821864,24452589998075,Data.p0124,true⟩) 5010592401390363895261 5010595045988697847101 24453083923738 24453096104045 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2172 ⟨5008280704127459452689,5008283347527785305602,24452577821864,24452589998075,Data.p0124,true⟩) 5010592401390363895261 5010595045988697847101 24453083923738 24453096104045 = true :=
  finish (i:=2172) mask leaf
end Psi094.Range34.Chunks.C0124
