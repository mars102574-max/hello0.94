import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1136
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6677331968
theorem step0 : Link 6677331968 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6677331968 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6677331968 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6677331968 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6677331968 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6677331968 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6677331968 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6677331968 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6677331968 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3184 (select marks 7) ⟨7341825046286388874628,7341829077736985293331,24873127364846,24873143686209,Data.p1136,true⟩) 7344125838939620747871 7344129871932345385727 24873472632125 24873488957584 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3184 ⟨7341825046286388874628,7341829077736985293331,24873127364846,24873143686209,Data.p1136,true⟩) 7344125838939620747871 7344129871932345385727 24873472632125 24873488957584 = true :=
  finish (i:=3184) mask leaf

end Psi094.Range34.Chunks.C1136
