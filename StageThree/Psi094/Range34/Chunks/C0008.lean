import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0008
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4311744512
theorem step0 : Link 4311744512 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4311744512 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4311744512 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4311744512 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4311744512 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2056 (select marks 3) ⟨4740791670514238206935,4740794177519135660551,24392230249795,24392241950870,Data.p0008,true⟩) 4743096285810009343057 4743098793969947464118 24392764899271 24392776604442 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2056 ⟨4740791670514238206935,4740794177519135660551,24392230249795,24392241950870,Data.p0008,true⟩) 4743096285810009343057 4743098793969947464118 24392764899271 24392776604442 = true :=
  finish (i:=2056) mask leaf
end Psi094.Range34.Chunks.C0008
