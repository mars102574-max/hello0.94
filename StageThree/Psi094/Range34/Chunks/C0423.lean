import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0423
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5182062592
theorem step0 : Link 5182062592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5182062592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5182062592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5182062592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5182062592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5182062592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5182062592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5182062592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5182062592 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2471 (select marks 7) ⟨5697719083107956315022,5697722099477649747944,24594386076187,24594399477102,Data.p0423,true⟩) 5700029291586318304509 5700032309255837804072 24594830949959 24594844354970 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2471 ⟨5697719083107956315022,5697722099477649747944,24594386076187,24594399477102,Data.p0423,true⟩) 5700029291586318304509 5700032309255837804072 24594830949959 24594844354970 = true :=
  finish (i:=2471) mask leaf

end Psi094.Range34.Chunks.C0423
