import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0009
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4313841664
theorem step0 : Link 4313841664 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4313841664 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4313841664 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4313841664 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4313841664 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2057 (select marks 3) ⟨4743096285810009343057,4743098793969947464118,24392764899271,24392776604442,Data.p0009,true⟩) 4745405098477549686617 4745407607794970827435 24393299288889 24393310998156 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2057 ⟨4743096285810009343057,4743098793969947464118,24392764899271,24392776604442,Data.p0009,true⟩) 4745405098477549686617 4745407607794970827435 24393299288889 24393310998156 = true :=
  finish (i:=2057) mask leaf
end Psi094.Range34.Chunks.C0009
