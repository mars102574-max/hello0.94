import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0031
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4359979008
theorem step0 : Link 4359979008 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4359979008 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4359979008 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4359979008 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4359979008 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2079 (select marks 3) ⟨4793853400004112216940,4793855933688312665746,24404461888235,24404473683518,Data.p0031,true⟩) 4796166601978489559358 4796169136829829685503 24404990624266 24405002423645 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2079 ⟨4793853400004112216940,4793855933688312665746,24404461888235,24404473683518,Data.p0031,true⟩) 4796166601978489559358 4796169136829829685503 24404990624266 24405002423645 = true :=
  finish (i:=2079) mask leaf
end Psi094.Range34.Chunks.C0031
