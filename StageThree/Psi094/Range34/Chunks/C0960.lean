import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0960
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6308233216
theorem step0 : Link 6308233216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6308233216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6308233216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6308233216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6308233216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6308233216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6308233216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6308233216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6308233216 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3008 (select marks 7) ⟨6936012200818103611254,6936015964934207085313,24810606427581,24810622028048,Data.p0960,true⟩) 6938318338869828669014 6938322104470438946066 24810971893464 24810987498027 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3008 ⟨6936012200818103611254,6936015964934207085313,24810606427581,24810622028048,Data.p0960,true⟩) 6938318338869828669014 6938322104470438946066 24810971893464 24810987498027 = true :=
  finish (i:=3008) mask leaf

end Psi094.Range34.Chunks.C0960
