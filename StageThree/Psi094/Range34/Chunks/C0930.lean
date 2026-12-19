import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0930
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6245318656
theorem step0 : Link 6245318656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6245318656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6245318656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6245318656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6245318656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6245318656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6245318656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6245318656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6245318656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2978 (select marks 7) ⟨6866820781837210824904,6866824501473649793188,24799585578768,24799601056355,Data.p0930,true⟩) 6869125846060480646058 6869129567170186153365 24799954725719 24799970207402 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2978 ⟨6866820781837210824904,6866824501473649793188,24799585578768,24799601056355,Data.p0930,true⟩) 6869125846060480646058 6869129567170186153365 24799954725719 24799970207402 = true :=
  finish (i:=2978) mask leaf

end Psi094.Range34.Chunks.C0930
