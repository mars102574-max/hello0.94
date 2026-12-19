import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0105
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4515168256
theorem step0 : Link 4515168256 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4515168256 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4515168256 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4515168256 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4515168256 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2153 (select marks 3) ⟨4964470444785242884501,4964473065505862042096,24442917357201,24442929455588,Data.p0105,true⟩) 4966779102397044850892 4966781724307642953576 24443427924362 24443440026845 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2153 ⟨4964470444785242884501,4964473065505862042096,24442917357201,24442929455588,Data.p0105,true⟩) 4966779102397044850892 4966781724307642953576 24443427924362 24443440026845 = true :=
  finish (i:=2153) mask leaf
end Psi094.Range34.Chunks.C0105
