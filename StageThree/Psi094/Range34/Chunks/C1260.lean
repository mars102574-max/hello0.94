import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1260
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6937378816
theorem step0 : Link 6937378816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6937378816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6937378816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6937378816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6937378816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6937378816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6937378816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6937378816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6937378816 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6937378816 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6937378816 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3308 (select marks 9) ⟨7627724256387582278334,7627728482607179743564,24915134455317,24915151284584,Data.p1260,true⟩) 7630033643127613967007 7630037870938853935934 24915466782152 24915483615515 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3308 ⟨7627724256387582278334,7627728482607179743564,24915134455317,24915151284584,Data.p1260,true⟩) 7630033643127613967007 7630037870938853935934 24915466782152 24915483615515 = true :=
  finish (i:=3308) mask leaf

end Psi094.Range34.Chunks.C1260
