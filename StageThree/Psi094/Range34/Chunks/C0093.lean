import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0093
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4490002432
theorem step0 : Link 4490002432 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4490002432 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4490002432 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4490002432 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4490002432 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2141 (select marks 3) ⟨4936788396737177490732,4936791003215938751692,24436771986492,24436784035727,Data.p0093,true⟩) 4939101227058149624366 4939103834724946623090 24437285414658 24437297467989 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2141 ⟨4936788396737177490732,4936791003215938751692,24436771986492,24436784035727,Data.p0093,true⟩) 4939101227058149624366 4939103834724946623090 24437285414658 24437297467989 = true :=
  finish (i:=2141) mask leaf
end Psi094.Range34.Chunks.C0093
