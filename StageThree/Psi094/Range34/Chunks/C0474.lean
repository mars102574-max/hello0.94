import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0474
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5289017344
theorem step0 : Link 5289017344 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5289017344 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5289017344 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5289017344 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5289017344 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5289017344 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5289017344 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5289017344 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5289017344 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2522 (select marks 7) ⟨5815337954147032169050,5815341037261331026257,24616848214513,24616861824324,Data.p0474,true⟩) 5817643428498544292336 5817646512927604998379 24617284093758 24617297707665 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2522 ⟨5815337954147032169050,5815341037261331026257,24616848214513,24616861824324,Data.p0474,true⟩) 5817643428498544292336 5817646512927604998379 24617284093758 24617297707665 = true :=
  finish (i:=2522) mask leaf

end Psi094.Range34.Chunks.C0474
