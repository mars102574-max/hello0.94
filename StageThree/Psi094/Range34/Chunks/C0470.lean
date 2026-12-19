import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0470
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5280628736
theorem step0 : Link 5280628736 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5280628736 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5280628736 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5280628736 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5280628736 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5280628736 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5280628736 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5280628736 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5280628736 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2518 (select marks 7) ⟨5806100452724770682516,5806103530574748074259,24615102967498,24615116560925,Data.p0470,true⟩) 5808410760570974164966 5808413839737084897589 24615539539030 24615553136553 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2518 ⟨5806100452724770682516,5806103530574748074259,24615102967498,24615116560925,Data.p0470,true⟩) 5808410760570974164966 5808413839737084897589 24615539539030 24615553136553 = true :=
  finish (i:=2518) mask leaf

end Psi094.Range34.Chunks.C0470
