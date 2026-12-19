import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0139
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4586471424
theorem step0 : Link 4586471424 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4586471424 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4586471424 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4586471424 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4586471424 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2187 (select marks 3) ⟨5042868519858807233487,5042871181219586008406,24460144997597,24460157235248,Data.p0139,true⟩) 5045178914323692424859 5045181576886922974045 24460647629044 24460659870791 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2187 ⟨5042868519858807233487,5042871181219586008406,24460144997597,24460157235248,Data.p0139,true⟩) 5045178914323692424859 5045181576886922974045 24460647629044 24460659870791 = true :=
  finish (i:=2187) mask leaf
end Psi094.Range34.Chunks.C0139
