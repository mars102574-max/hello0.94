import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0213
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4741660672
theorem step0 : Link 4741660672 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4741660672 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4741660672 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4741660672 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4741660672 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2261 (select marks 3) ⟨5213522700095886067132,5213525451322113314248,24496732661677,24496745202432,Data.p0213,true⟩) 5215827314354987219116 5215830066805872874756 24497218846110 24497231390961 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2261 ⟨5213522700095886067132,5213525451322113314248,24496732661677,24496745202432,Data.p0213,true⟩) 5215827314354987219116 5215830066805872874756 24497218846110 24497231390961 = true :=
  finish (i:=2261) mask leaf
end Psi094.Range34.Chunks.C0213
