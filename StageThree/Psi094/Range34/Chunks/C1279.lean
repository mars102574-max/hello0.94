import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1279
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6977224704
theorem step0 : Link 6977224704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6977224704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6977224704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6977224704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6977224704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6977224704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6977224704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6977224704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6977224704 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6977224704 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6977224704 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3327 (select marks 9) ⟨7671530555235590105299,7671534811708623976527,24921431552455,24921448459546,Data.p1279,true⟩) 7673835192351883152081 7673839450419994833604 24921761981690 24921778892877 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3327 ⟨7671530555235590105299,7671534811708623976527,24921431552455,24921448459546,Data.p1279,true⟩) 7673835192351883152081 7673839450419994833604 24921761981690 24921778892877 = true :=
  finish (i:=3327) mask leaf

end Psi094.Range34.Chunks.C1279
