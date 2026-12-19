import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1461
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7358906368
theorem step0 : Link 7358906368 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7358906368 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7358906368 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7358906368 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7358906368 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7358906368 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7358906368 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7358906368 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7358906368 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7358906368 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7358906368 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3509 (select marks 9) ⟨8091193273179878904303,8091197826457028893218,24979991193661,24980008846224,Data.p1461,true⟩) 8093497354580982591025 8093501909517252339545 24980304486950 24980322143609 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3509 ⟨8091193273179878904303,8091197826457028893218,24979991193661,24980008846224,Data.p1461,true⟩) 8093497354580982591025 8093501909517252339545 24980304486950 24980322143609 = true :=
  finish (i:=3509) mask leaf

end Psi094.Range34.Chunks.C1461
