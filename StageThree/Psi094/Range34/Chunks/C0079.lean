import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0079
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4460642304
theorem step0 : Link 4460642304 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4460642304 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4460642304 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4460642304 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4460642304 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2127 (select marks 3) ⟨4904529197615552763547,4904531787559324313699,24429558703885,24429570695776,Data.p0079,true⟩) 4906827408219367503653 4906829999338923314712 24430075510678 24430087506665 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2127 ⟨4904529197615552763547,4904531787559324313699,24429558703885,24429570695776,Data.p0079,true⟩) 4906827408219367503653 4906829999338923314712 24430075510678 24430087506665 = true :=
  finish (i:=2127) mask leaf
end Psi094.Range34.Chunks.C0079
