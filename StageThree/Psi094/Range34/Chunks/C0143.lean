import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0143
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4594860032
theorem step0 : Link 4594860032 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4594860032 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4594860032 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4594860032 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4594860032 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2191 (select marks 3) ⟨5052099815385221353940,5052102481552476822984,24462154146208,24462166400243,Data.p0143,true⟩) 5054408002298715831500 5054410669668637176882 24462655860231 24462668118362 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2191 ⟨5052099815385221353940,5052102481552476822984,24462154146208,24462166400243,Data.p0143,true⟩) 5054408002298715831500 5054410669668637176882 24462655860231 24462668118362 = true :=
  finish (i:=2191) mask leaf
end Psi094.Range34.Chunks.C0143
