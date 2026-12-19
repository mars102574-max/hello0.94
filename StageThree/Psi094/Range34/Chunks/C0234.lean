import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0234
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4785700864
theorem step0 : Link 4785700864 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4785700864 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4785700864 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4785700864 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4785700864 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2282 (select marks 3) ⟨5261940440900198516163,5261943217928717023311,24506897659026,24506910285797,Data.p0234,true⟩) 5264240974977271521194 5264243753235434241091 24507379370325 24507392001192 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2282 ⟨5261940440900198516163,5261943217928717023311,24506897659026,24506910285797,Data.p0234,true⟩) 5264240974977271521194 5264243753235434241091 24507379370325 24507392001192 = true :=
  finish (i:=2282) mask leaf
end Psi094.Range34.Chunks.C0234
