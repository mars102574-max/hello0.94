import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0188
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4689231872
theorem step0 : Link 4689231872 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4689231872 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4689231872 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4689231872 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4689231872 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2236 (select marks 3) ⟨5155871790803451100324,5155874511505319156341,24484507651239,24484520089594,Data.p0188,true⟩) 5158179833832686570929 5158182555752483339863 24484999270361 24485011712812 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2236 ⟨5155871790803451100324,5155874511505319156341,24484507651239,24484520089594,Data.p0188,true⟩) 5158179833832686570929 5158182555752483339863 24484999270361 24485011712812 = true :=
  finish (i:=2236) mask leaf
end Psi094.Range34.Chunks.C0188
