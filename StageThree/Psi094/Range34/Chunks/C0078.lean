import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0078
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4458545152
theorem step0 : Link 4458545152 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4458545152 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4458545152 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4458545152 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4458545152 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2126 (select marks 3) ⟨4902220042438643047400,4902222631201358131903,24429041654058,24429053641853,Data.p0078,true⟩) 4904529197615552763547 4904531787559324313699 24429558703885 24429570695776 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2126 ⟨4902220042438643047400,4902222631201358131903,24429041654058,24429053641853,Data.p0078,true⟩) 4904529197615552763547 4904531787559324313699 24429558703885 24429570695776 = true :=
  finish (i:=2126) mask leaf
end Psi094.Range34.Chunks.C0078
