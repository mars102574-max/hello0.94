import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0090
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4483710976
theorem step0 : Link 4483710976 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4483710976 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4483710976 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4483710976 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4483710976 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2138 (select marks 3) ⟨4929876759261652857074,4929879362192134930052,24435230261907,24435242298854,Data.p0090,true⟩) 4932173927153660367183 4932176531263118062565 24435744410340 24435756451383 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2138 ⟨4929876759261652857074,4929879362192134930052,24435230261907,24435242298854,Data.p0090,true⟩) 4932173927153660367183 4932176531263118062565 24435744410340 24435756451383 = true :=
  finish (i:=2138) mask leaf
end Psi094.Range34.Chunks.C0090
