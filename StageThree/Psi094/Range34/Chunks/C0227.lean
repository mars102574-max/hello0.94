import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0227
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4771020800
theorem step0 : Link 4771020800 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4771020800 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4771020800 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4771020800 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4771020800 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2275 (select marks 3) ⟨5245806645479264990527,5245809413893748984855,24503519757662,24503532355761,Data.p0227,true⟩) 5248106531762630815517 5248109301404030696378 24504002950830 24504015553025 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2275 ⟨5245806645479264990527,5245809413893748984855,24503519757662,24503532355761,Data.p0227,true⟩) 5248106531762630815517 5248109301404030696378 24504002950830 24504015553025 = true :=
  finish (i:=2275) mask leaf
end Psi094.Range34.Chunks.C0227
