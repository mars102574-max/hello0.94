import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0214
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4743757824
theorem step0 : Link 4743757824 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4743757824 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4743757824 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4743757824 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4743757824 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2262 (select marks 3) ⟨5215827314354987219116,5215830066805872874756,24497218846110,24497231390961,Data.p0214,true⟩) 5218133603443726360016 5218136357120497496151 24497704815652 24497717364599 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2262 ⟨5215827314354987219116,5215830066805872874756,24497218846110,24497231390961,Data.p0214,true⟩) 5218133603443726360016 5218136357120497496151 24497704815652 24497717364599 = true :=
  finish (i:=2262) mask leaf
end Psi094.Range34.Chunks.C0214
