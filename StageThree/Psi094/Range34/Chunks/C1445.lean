import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1445
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7325351936
theorem step0 : Link 7325351936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7325351936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7325351936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7325351936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7325351936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7325351936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7325351936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7325351936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7325351936 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7325351936 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7325351936 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3493 (select marks 9) ⟨8054291969829338457026,8054296496578310927481,24974966321988,24974983909015,Data.p1445,true⟩) 8056598709724996523850 8056603238129314750223 24975281050154 24975298641277 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3493 ⟨8054291969829338457026,8054296496578310927481,24974966321988,24974983909015,Data.p1445,true⟩) 8056598709724996523850 8056603238129314750223 24975281050154 24975298641277 = true :=
  finish (i:=3493) mask leaf

end Psi094.Range34.Chunks.C1445
