import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2269
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9053405184
theorem step0 : Link 9053405184 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9053405184 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9053405184 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9053405184 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9053405184 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9053405184 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9053405184 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9053405184 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9053405184 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9053405184 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9053405184 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4317 (select marks 9) ⟨9954320061599249313418,9954326076695510214070,25207840530692,25207861492823,Data.p2269,true⟩) 9956628846772123076535 9956634863822715376308 25208095192118 25208116158345 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4317 ⟨9954320061599249313418,9954326076695510214070,25207840530692,25207861492823,Data.p2269,true⟩) 9956628846772123076535 9956634863822715376308 25208095192118 25208116158345 = true :=
  finish (i:=4317) mask leaf

end Psi094.Range34.Chunks.C2269
