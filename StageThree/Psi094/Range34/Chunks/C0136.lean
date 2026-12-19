import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0136
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4580179968
theorem step0 : Link 4580179968 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4580179968 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4580179968 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4580179968 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4580179968 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2184 (select marks 3) ⟨5035956296193920355263,5035958953959257593629,24458635723127,24458647948490,Data.p0136,true⟩) 5038261656391782145090 5038264315355930632488 24459139044849 24459151274308 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2184 ⟨5035956296193920355263,5035958953959257593629,24458635723127,24458647948490,Data.p0136,true⟩) 5038261656391782145090 5038264315355930632488 24459139044849 24459151274308 = true :=
  finish (i:=2184) mask leaf
end Psi094.Range34.Chunks.C0136
