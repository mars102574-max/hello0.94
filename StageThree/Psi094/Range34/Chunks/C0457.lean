import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0457
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5253365760
theorem step0 : Link 5253365760 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5253365760 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5253365760 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5253365760 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5253365760 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5253365760 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5253365760 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5253365760 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5253365760 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2505 (select marks 7) ⟨5776133000856225516608,5776136061600413798515,24609411706381,24609425246560,Data.p0457,true⟩) 5778432992392930680665 5778436054442870098134 24609850543115 24609864087390 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2505 ⟨5776133000856225516608,5776136061600413798515,24609411706381,24609425246560,Data.p0457,true⟩) 5778432992392930680665 5778436054442870098134 24609850543115 24609864087390 = true :=
  finish (i:=2505) mask leaf

end Psi094.Range34.Chunks.C0457
