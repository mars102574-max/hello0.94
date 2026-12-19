import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0742
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5851054080
theorem step0 : Link 5851054080 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5851054080 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5851054080 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5851054080 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5851054080 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5851054080 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5851054080 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5851054080 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5851054080 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2790 (select marks 7) ⟨6433302872359286852925,6433306320892085133538,24727886522582,24727901230121,Data.p0742,true⟩) 6435607319525578328607 6435610769465250810839 24728280539674 24728295251309 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2790 ⟨6433302872359286852925,6433306320892085133538,24727886522582,24727901230121,Data.p0742,true⟩) 6435607319525578328607 6435610769465250810839 24728280539674 24728295251309 = true :=
  finish (i:=2790) mask leaf

end Psi094.Range34.Chunks.C0742
