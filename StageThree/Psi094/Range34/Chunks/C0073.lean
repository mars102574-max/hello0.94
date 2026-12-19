import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0073
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4448059392
theorem step0 : Link 4448059392 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4448059392 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4448059392 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4448059392 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4448059392 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2121 (select marks 3) ⟨4890688960588751611164,4890691543458843526809,24426452751415,24426464718730,Data.p0073,true⟩) 4892992643754761791071 4892995227801404345235 24426971019845 24426982991256 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2121 ⟨4890688960588751611164,4890691543458843526809,24426452751415,24426464718730,Data.p0073,true⟩) 4892992643754761791071 4892995227801404345235 24426971019845 24426982991256 = true :=
  finish (i:=2121) mask leaf
end Psi094.Range34.Chunks.C0073
