import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0036
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4370464768
theorem step0 : Link 4370464768 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4370464768 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4370464768 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4370464768 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4370464768 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2084 (select marks 3) ⟨4805383014529949375076,4805385554034860496492,24407103029442,24407114845205,Data.p0036,true⟩) 4807693659916319114591 4807696200588787586126 24407630497210 24407642317069 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2084 ⟨4805383014529949375076,4805385554034860496492,24407103029442,24407114845205,Data.p0036,true⟩) 4807693659916319114591 4807696200588787586126 24407630497210 24407642317069 = true :=
  finish (i:=2084) mask leaf
end Psi094.Range34.Chunks.C0036
