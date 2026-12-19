import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0424
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5184159744
theorem step0 : Link 5184159744 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5184159744 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5184159744 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5184159744 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5184159744 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5184159744 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5184159744 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5184159744 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5184159744 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2472 (select marks 7) ⟨5700029291586318304509,5700032309255837804072,24594830949959,24594844354970,Data.p0424,true⟩) 5702330995056473718119 5702334014021320650847 24595275643803 24595289052910 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2472 ⟨5700029291586318304509,5700032309255837804072,24594830949959,24594844354970,Data.p0424,true⟩) 5702330995056473718119 5702334014021320650847 24595275643803 24595289052910 = true :=
  finish (i:=2472) mask leaf

end Psi094.Range34.Chunks.C0424
