import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0005
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4305453056
theorem step0 : Link 4305453056 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4305453056 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4305453056 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4305453056 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4305453056 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2053 (select marks 3) ⟨4733878107365334063785,4733880610874245256570,24390624739710,24390636428497,Data.p0005,true⟩) 4736181127908907334159 4736183632604090622123 24391160170265 24391171863148 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2053 ⟨4733878107365334063785,4733880610874245256570,24390624739710,24390636428497,Data.p0005,true⟩) 4736181127908907334159 4736183632604090622123 24391160170265 24391171863148 = true :=
  finish (i:=2053) mask leaf
end Psi094.Range34.Chunks.C0005
