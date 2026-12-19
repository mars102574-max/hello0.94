import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0409
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5152702464
theorem step0 : Link 5152702464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5152702464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5152702464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5152702464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5152702464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5152702464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5152702464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5152702464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5152702464 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2457 (select marks 7) ⟨5665448667197060482758,5665451665446529801713,24588138868817,24588152212388,Data.p0409,true⟩) 5667756862852399649345 5667759862395700591105 24588586276984 24588599624651 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2457 ⟨5665448667197060482758,5665451665446529801713,24588138868817,24588152212388,Data.p0409,true⟩) 5667756862852399649345 5667759862395700591105 24588586276984 24588599624651 = true :=
  finish (i:=2457) mask leaf

end Psi094.Range34.Chunks.C0409
