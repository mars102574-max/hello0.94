import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0004
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4303355904
theorem step0 : Link 4303355904 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4303355904 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4303355904 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4303355904 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4303355904 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2052 (select marks 3) ⟨4731571864981696873232,4731574367336103022855,24390089048275,24390100732966,Data.p0004,true⟩) 4733878107365334063785 4733880610874245256570 24390624739710 24390636428497 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2052 ⟨4731571864981696873232,4731574367336103022855,24390089048275,24390100732966,Data.p0004,true⟩) 4733878107365334063785 4733880610874245256570 24390624739710 24390636428497 = true :=
  finish (i:=2052) mask leaf
end Psi094.Range34.Chunks.C0004
