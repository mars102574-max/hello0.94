import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0685
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5731516416
theorem step0 : Link 5731516416 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5731516416 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5731516416 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5731516416 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5731516416 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5731516416 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5731516416 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5731516416 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5731516416 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2733 (select marks 7) ⟨6301886019082944528248,6301889387866937803442,24705190887533,24705205361600,Data.p0685,true⟩) 6304191600420017887354 6304194970591928412010 24705593120879 24705607599042 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2733 ⟨6301886019082944528248,6301889387866937803442,24705190887533,24705205361600,Data.p0685,true⟩) 6304191600420017887354 6304194970591928412010 24705593120879 24705607599042 = true :=
  finish (i:=2733) mask leaf

end Psi094.Range34.Chunks.C0685
