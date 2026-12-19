import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1082
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6564085760
theorem step0 : Link 6564085760 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6564085760 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6564085760 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6564085760 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6564085760 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6564085760 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6564085760 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6564085760 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6564085760 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3130 (select marks 7) ⟨7217283949778646391838,7217287897871640199943,24854320064123,24854336164302,Data.p1082,true⟩) 7219594100551837841496 7219598050175065054710 24854671287187 24854687391462 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3130 ⟨7217283949778646391838,7217287897871640199943,24854320064123,24854336164302,Data.p1082,true⟩) 7219594100551837841496 7219598050175065054710 24854671287187 24854687391462 = true :=
  finish (i:=3130) mask leaf

end Psi094.Range34.Chunks.C1082
