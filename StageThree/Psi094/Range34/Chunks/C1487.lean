import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1487
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7413432320
theorem step0 : Link 7413432320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7413432320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7413432320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7413432320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7413432320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7413432320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7413432320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7413432320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7413432320 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7413432320 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7413432320 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3535 (select marks 9) ⟨8151154609181596844950,8151159205926323806621,24988107945979,24988125705038,Data.p1487,true⟩) 8153459326680408486600 8153463925096612763738 24988418935296 24988436698451 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3535 ⟨8151154609181596844950,8151159205926323806621,24988107945979,24988125705038,Data.p1487,true⟩) 8153459326680408486600 8153463925096612763738 24988418935296 24988436698451 = true :=
  finish (i:=3535) mask leaf

end Psi094.Range34.Chunks.C1487
