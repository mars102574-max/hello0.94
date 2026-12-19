import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0212
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4739563520
theorem step0 : Link 4739563520 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4739563520 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4739563520 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4739563520 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4739563520 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2260 (select marks 3) ⟨5211209643624570291891,5211212393621991356279,24496246262166,24496258798825,Data.p0212,true⟩) 5213522700095886067132 5213525451322113314248 24496732661677 24496745202432 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2260 ⟨5211209643624570291891,5211212393621991356279,24496246262166,24496258798825,Data.p0212,true⟩) 5213522700095886067132 5213525451322113314248 24496732661677 24496745202432 = true :=
  finish (i:=2260) mask leaf
end Psi094.Range34.Chunks.C0212
