import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2295
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9107931136
theorem step0 : Link 9107931136 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9107931136 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9107931136 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9107931136 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9107931136 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9107931136 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9107931136 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9107931136 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9107931136 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9107931136 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9107931136 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4343 (select marks 9) ⟨10014272032893100929078,10014278098868464653177,25214442633061,25214463701688,Data.p2295,true⟩) 10016572358031223073872 10016578425975234632487 25214695770070 25214716842793 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4343 ⟨10014272032893100929078,10014278098868464653177,25214442633061,25214463701688,Data.p2295,true⟩) 10016572358031223073872 10016578425975234632487 25214695770070 25214716842793 = true :=
  finish (i:=4343) mask leaf

end Psi094.Range34.Chunks.C2295
