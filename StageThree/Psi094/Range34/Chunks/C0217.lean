import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0217
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4750049280
theorem step0 : Link 4750049280 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4750049280 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4750049280 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4750049280 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4750049280 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2265 (select marks 3) ⟨5222747641553178629749,5222750397683511453581,24498676110828,24498688667967,Data.p0217,true⟩) 5225060037309034895830 5225062794671248603194 24499161436841 24499173998076 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2265 ⟨5222747641553178629749,5222750397683511453581,24498676110828,24498688667967,Data.p0217,true⟩) 5225060037309034895830 5225062794671248603194 24499161436841 24499173998076 = true :=
  finish (i:=2265) mask leaf
end Psi094.Range34.Chunks.C0217
