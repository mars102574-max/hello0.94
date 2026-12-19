import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2588
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9722396672
theorem step0 : Link 9722396672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9722396672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9722396672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9722396672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9722396672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9722396672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9722396672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9722396672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9722396672 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9722396672 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9722396672 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4636 (select marks 9) ⟨10689935740913131839534,10689942397027403574158,25286225235728,25286247504483,Data.p2588,true⟩) 10692234294845956309948 10692240953005717613887 25286462375796 25286484648647 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4636 ⟨10689935740913131839534,10689942397027403574158,25286225235728,25286247504483,Data.p2588,true⟩) 10692234294845956309948 10692240953005717613887 25286462375796 25286484648647 = true :=
  finish (i:=4636) mask leaf

end Psi094.Range34.Chunks.C2588
