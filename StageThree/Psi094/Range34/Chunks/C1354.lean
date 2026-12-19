import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1354
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7134511104
theorem step0 : Link 7134511104 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7134511104 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7134511104 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7134511104 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7134511104 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7134511104 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7134511104 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7134511104 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7134511104 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7134511104 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7134511104 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3402 (select marks 9) ⟨7844504451393683015057,7844508828734731942828,24945942223609,24945959437900,Data.p1354,true⟩) 7846802723470254556400 7846807102428415229704 24946265369260 24946282587647 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3402 ⟨7844504451393683015057,7844508828734731942828,24945942223609,24945959437900,Data.p1354,true⟩) 7846802723470254556400 7846807102428415229704 24946265369260 24946282587647 = true :=
  finish (i:=3402) mask leaf

end Psi094.Range34.Chunks.C1354
