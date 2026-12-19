import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1853
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8180989952
theorem step0 : Link 8180989952 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8180989952 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8180989952 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8180989952 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8180989952 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8180989952 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8180989952 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8180989952 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8180989952 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8180989952 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8180989952 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3901 (select marks 9) ⟨8995065659647027579343,8995070893347313405895,25096430503389,25096449761584,Data.p1853,true⟩) 8997372410992122009960 8997377646488009134322 25096712318532 25096731580823 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3901 ⟨8995065659647027579343,8995070893347313405895,25096430503389,25096449761584,Data.p1853,true⟩) 8997372410992122009960 8997377646488009134322 25096712318532 25096731580823 = true :=
  finish (i:=3901) mask leaf

end Psi094.Range34.Chunks.C1853
