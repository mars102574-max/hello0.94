import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0030
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4357881856
theorem step0 : Link 4357881856 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4357881856 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4357881856 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4357881856 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4357881856 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2078 (select marks 3) ⟨4791547069141955148204,4791549601662815130817,24403932897816,24403944689003,Data.p0030,true⟩) 4793853400004112216940 4793855933688312665746 24404461888235 24404473683518 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2078 ⟨4791547069141955148204,4791549601662815130817,24403932897816,24403944689003,Data.p0030,true⟩) 4793853400004112216940 4793855933688312665746 24404461888235 24404473683518 = true :=
  finish (i:=2078) mask leaf
end Psi094.Range34.Chunks.C0030
