import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0999
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6390022144
theorem step0 : Link 6390022144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6390022144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6390022144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6390022144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6390022144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6390022144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6390022144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6390022144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6390022144 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3047 (select marks 7) ⟨7025916729810897192750,7025920552045789907466,24824770342095,24824786102306,Data.p0999,true⟩) 7028224283454309798197 7028228107188369614345 24825131130940 24825146895247 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3047 ⟨7025916729810897192750,7025920552045789907466,24824770342095,24824786102306,Data.p0999,true⟩) 7028224283454309798197 7028228107188369614345 24825131130940 24825146895247 = true :=
  finish (i:=3047) mask leaf

end Psi094.Range34.Chunks.C0999
