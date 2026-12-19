import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0151
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4611637248
theorem step0 : Link 4611637248 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4611637248 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4611637248 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4611637248 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4611637248 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2199 (select marks 3) ⟨5070548086494094696392,5070550762324892951425,24466161462725,24466173749528,Data.p0151,true⟩) 5072850375780962412111 5072853052814078774736 24466661351907 24466673642806 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2199 ⟨5070548086494094696392,5070550762324892951425,24466161462725,24466173749528,Data.p0151,true⟩) 5072850375780962412111 5072853052814078774736 24466661351907 24466673642806 = true :=
  finish (i:=2199) mask leaf
end Psi094.Range34.Chunks.C0151
