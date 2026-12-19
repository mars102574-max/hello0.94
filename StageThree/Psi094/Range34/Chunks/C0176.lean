import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0176
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4664066048
theorem step0 : Link 4664066048 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4664066048 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4664066048 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4664066048 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4664066048 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2224 (select marks 3) ⟨5128185407487870112976,5128188113606425282195,24478591011886,24478603401089,Data.p0176,true⟩) 5130490187997000706884 5130492895327688817540 24479085283045 24479097676344 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2224 ⟨5128185407487870112976,5128188113606425282195,24478591011886,24478603401089,Data.p0176,true⟩) 5130490187997000706884 5130492895327688817540 24479085283045 24479097676344 = true :=
  finish (i:=2224) mask leaf
end Psi094.Range34.Chunks.C0176
