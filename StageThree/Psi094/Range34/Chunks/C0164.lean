import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0164
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4638900224
theorem step0 : Link 4638900224 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4638900224 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4638900224 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4638900224 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4638900224 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2212 (select marks 3) ⟨5100519909855076806419,5100522601407163431563,24472642361526,24472654701577,Data.p0164,true⟩) 5102823885726712628791 5102826578486411468404 24473139313495 24473151657642 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2212 ⟨5100519909855076806419,5100522601407163431563,24472642361526,24472654701577,Data.p0164,true⟩) 5102823885726712628791 5102826578486411468404 24473139313495 24473151657642 = true :=
  finish (i:=2212) mask leaf
end Psi094.Range34.Chunks.C0164
