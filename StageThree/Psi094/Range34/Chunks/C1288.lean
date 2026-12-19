import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1288
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6996099072
theorem step0 : Link 6996099072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6996099072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6996099072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6996099072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6996099072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6996099072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6996099072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6996099072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6996099072 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6996099072 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6996099072 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3336 (select marks 9) ⟨7692293090076483039020,7692297360937068486014,24924401846727,24924418790682,Data.p1288,true⟩) 7694605005600676520077 7694609278064560854365 24924731384643 24924748332694 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3336 ⟨7692293090076483039020,7692297360937068486014,24924401846727,24924418790682,Data.p1288,true⟩) 7694605005600676520077 7694609278064560854365 24924731384643 24924748332694 = true :=
  finish (i:=3336) mask leaf

end Psi094.Range34.Chunks.C1288
