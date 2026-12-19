import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0013
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4322230272
theorem step0 : Link 4322230272 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4322230272 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4322230272 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4322230272 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4322230272 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2061 (select marks 3) ⟨4752323460218271384553,4752325973006088479473,24394900901139,24394912622694,Data.p0013,true⟩) 4754624290435620411062 4754626804378273563522 24395434253859 24395445979510 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2061 ⟨4752323460218271384553,4752325973006088479473,24394900901139,24394912622694,Data.p0013,true⟩) 4754624290435620411062 4754626804378273563522 24395434253859 24395445979510 = true :=
  finish (i:=2061) mask leaf
end Psi094.Range34.Chunks.C0013
