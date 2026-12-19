import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0071
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4443865088
theorem step0 : Link 4443865088 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4443865088 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4443865088 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4443865088 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4443865088 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2119 (select marks 3) ⟨4886082363837180364311,4886084944355561886664,24425415481102,24425427440225,Data.p0071,true⟩) 4888385167578185024621 4888387749272003079442 24425934238579 24425946201798 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2119 ⟨4886082363837180364311,4886084944355561886664,24425415481102,24425427440225,Data.p0071,true⟩) 4888385167578185024621 4888387749272003079442 24425934238579 24425946201798 = true :=
  finish (i:=2119) mask leaf
end Psi094.Range34.Chunks.C0071
