import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0181
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4674551808
theorem step0 : Link 4674551808 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4674551808 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4674551808 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4674551808 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4674551808 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2229 (select marks 3) ⟨5139717155981760452583,5139719868168501798893,24481060148715,24481072558398,Data.p0181,true⟩) 5142027885316080206590 5142030598719786060712 24481553311389 24481565725168 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2229 ⟨5139717155981760452583,5139719868168501798893,24481060148715,24481072558398,Data.p0181,true⟩) 5142027885316080206590 5142030598719786060712 24481553311389 24481565725168 = true :=
  finish (i:=2229) mask leaf
end Psi094.Range34.Chunks.C0181
