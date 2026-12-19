import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0204
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4722786304
theorem step0 : Link 4722786304 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4722786304 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4722786304 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4722786304 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4722786304 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2252 (select marks 3) ⟨5192765792693356887322,5192768532904863313472,24492347300309,24492359804200,Data.p0204,true⟩) 5195067410426964447611 5195070151858464150496 24492835427332 24492847935319 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2252 ⟨5192765792693356887322,5192768532904863313472,24492347300309,24492359804200,Data.p0204,true⟩) 5195067410426964447611 5195070151858464150496 24492835427332 24492847935319 = true :=
  finish (i:=2252) mask leaf
end Psi094.Range34.Chunks.C0204
