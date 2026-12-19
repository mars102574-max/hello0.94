import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0084
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4471128064
theorem step0 : Link 4471128064 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4471128064 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4471128064 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4471128064 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4471128064 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2132 (select marks 3) ⟨4916049882685210177212,4916052478526467512735,24432140312107,24432152324478,Data.p0084,true⟩) 4918352770556998053638 4918355367578133050096 24432655907157 24432667923624 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2132 ⟨4916049882685210177212,4916052478526467512735,24432140312107,24432152324478,Data.p0084,true⟩) 4918352770556998053638 4918355367578133050096 24432655907157 24432667923624 = true :=
  finish (i:=2132) mask leaf
end Psi094.Range34.Chunks.C0084
