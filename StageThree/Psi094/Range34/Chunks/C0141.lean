import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0141
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4590665728
theorem step0 : Link 4590665728 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4590665728 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4590665728 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4590665728 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4590665728 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2189 (select marks 3) ⟨5047481736704108429190,5047484400466183833097,24461150030821,24461162276664,Data.p0141,true⟩) 5049789657686306074790 5049792322650215590901 24461652203143 24461664453082 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2189 ⟨5047481736704108429190,5047484400466183833097,24461150030821,24461162276664,Data.p0141,true⟩) 5049789657686306074790 5049792322650215590901 24461652203143 24461664453082 = true :=
  finish (i:=2189) mask leaf
end Psi094.Range34.Chunks.C0141
