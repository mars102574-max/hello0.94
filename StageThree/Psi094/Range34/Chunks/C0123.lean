import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0123
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4552916992
theorem step0 : Link 4552916992 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4552916992 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4552916992 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4552916992 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4552916992 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2171 (select marks 3) ⟨5005979019029160906283,5005981661237012857202,24452071486924,24452083659039,Data.p0123,true⟩) 5008280704127459452689 5008283347527785305602 24452577821864 24452589998075 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2171 ⟨5005979019029160906283,5005981661237012857202,24452071486924,24452083659039,Data.p0123,true⟩) 5008280704127459452689 5008283347527785305602 24452577821864 24452589998075 = true :=
  finish (i:=2171) mask leaf
end Psi094.Range34.Chunks.C0123
