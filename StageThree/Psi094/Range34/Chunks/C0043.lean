import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0043
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4385144832
theorem step0 : Link 4385144832 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4385144832 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4385144832 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4385144832 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4385144832 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2091 (select marks 3) ⟨4821535537627411371482,4821538085301185777240,24410790000930,24410801845365,Data.p0043,true⟩) 4823834322394071180878 4823836871267062578004 24411315703321 24411327551852 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2091 ⟨4821535537627411371482,4821538085301185777240,24410790000930,24410801845365,Data.p0043,true⟩) 4823834322394071180878 4823836871267062578004 24411315703321 24411327551852 = true :=
  finish (i:=2091) mask leaf
end Psi094.Range34.Chunks.C0043
