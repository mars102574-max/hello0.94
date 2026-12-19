import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0092
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4487905280
theorem step0 : Link 4487905280 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4487905280 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4487905280 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4487905280 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4487905280 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2140 (select marks 3) ⟨4934483483571562357223,4934486088866694042512,24436258318461,24436270363600,Data.p0092,true⟩) 4936788396737177490732 4936791003215938751692 24436771986492 24436784035727 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2140 ⟨4934483483571562357223,4934486088866694042512,24436258318461,24436270363600,Data.p0092,true⟩) 4936788396737177490732 4936791003215938751692 24436771986492 24436784035727 = true :=
  finish (i:=2140) mask leaf
end Psi094.Range34.Chunks.C0092
