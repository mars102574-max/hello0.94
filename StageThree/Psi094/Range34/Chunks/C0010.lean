import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0010
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4315938816
theorem step0 : Link 4315938816 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4315938816 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4315938816 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4315938816 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4315938816 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2058 (select marks 3) ⟨4745405098477549686617,4745407607794970827435,24393299288889,24393310998156,Data.p0010,true⟩) 4747715571711069824532 4747718082187132979776 24393833418905 24393845132268 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2058 ⟨4745405098477549686617,4745407607794970827435,24393299288889,24393310998156,Data.p0010,true⟩) 4747715571711069824532 4747718082187132979776 24393833418905 24393845132268 = true :=
  finish (i:=2058) mask leaf
end Psi094.Range34.Chunks.C0010
