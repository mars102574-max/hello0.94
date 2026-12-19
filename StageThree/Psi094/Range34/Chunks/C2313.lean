import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2313
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9145679872
theorem step0 : Link 9145679872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9145679872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9145679872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9145679872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9145679872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9145679872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9145679872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9145679872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9145679872 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9145679872 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9145679872 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4361 (select marks 9) ⟨10055771306410256820985,10055777407778378704270,25218990206395,25219011348750,Data.p2313,true⟩) 10058079183399024609663 10058085286724663678381 25219242298703 25219263445154 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4361 ⟨10055771306410256820985,10055777407778378704270,25218990206395,25219011348750,Data.p2313,true⟩) 10058079183399024609663 10058085286724663678381 25219242298703 25219263445154 = true :=
  finish (i:=4361) mask leaf

end Psi094.Range34.Chunks.C2313
