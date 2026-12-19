import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1918
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8317304832
theorem step0 : Link 8317304832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8317304832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8317304832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8317304832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8317304832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8317304832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8317304832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8317304832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8317304832 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8317304832 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8317304832 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3966 (select marks 9) ⟨9144988180663456650910,9144993532426515411751,25114599878369,25114619402804,Data.p1918,true⟩) 9147291001292021053595 9147296354870323892869 25114877075279 25114896603810 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3966 ⟨9144988180663456650910,9144993532426515411751,25114599878369,25114619402804,Data.p1918,true⟩) 9147291001292021053595 9147296354870323892869 25114877075279 25114896603810 = true :=
  finish (i:=3966) mask leaf

end Psi094.Range34.Chunks.C1918
