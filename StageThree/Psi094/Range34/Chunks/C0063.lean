import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0063
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4427087872
theorem step0 : Link 4427087872 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4427087872 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4427087872 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4427087872 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4427087872 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2111 (select marks 3) ⟨4867637481904815494448,4867640053020522126899,24421256586437,24421268512792,Data.p0063,true⟩) 4869950455970552362503 4869953028264160086752 24421777309380 24421789239831 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2111 ⟨4867637481904815494448,4867640053020522126899,24421256586437,24421268512792,Data.p0063,true⟩) 4869950455970552362503 4869953028264160086752 24421777309380 24421789239831 = true :=
  finish (i:=2111) mask leaf
end Psi094.Range34.Chunks.C0063
