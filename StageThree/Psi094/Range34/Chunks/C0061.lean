import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0061
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4422893568
theorem step0 : Link 4422893568 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4422893568 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4422893568 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4422893568 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4422893568 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2109 (select marks 3) ⟨4863027775093096747952,4863030343862301357211,24420214400122,24420226318285,Data.p0061,true⟩) 4865335253553747259204 4865337823497375918370 24420735616762 24420747539021 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2109 ⟨4863027775093096747952,4863030343862301357211,24420214400122,24420226318285,Data.p0061,true⟩) 4865335253553747259204 4865337823497375918370 24420735616762 24420747539021 = true :=
  finish (i:=2109) mask leaf
end Psi094.Range34.Chunks.C0061
