import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1081
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6561988608
theorem step0 : Link 6561988608 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6561988608 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6561988608 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6561988608 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6561988608 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6561988608 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6561988608 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6561988608 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6561988608 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3129 (select marks 7) ⟨7214985525529992929997,7214989472100016649417,24853968728829,24853984824912,Data.p1081,true⟩) 7217283949778646391838 7217287897871640199943 24854320064123 24854336164302 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3129 ⟨7214985525529992929997,7214989472100016649417,24853968728829,24853984824912,Data.p1081,true⟩) 7217283949778646391838 7217287897871640199943 24854320064123 24854336164302 = true :=
  finish (i:=3129) mask leaf

end Psi094.Range34.Chunks.C1081
