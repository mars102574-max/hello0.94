import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0658
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5674893312
theorem step0 : Link 5674893312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5674893312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5674893312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5674893312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5674893312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5674893312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5674893312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5674893312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5674893312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2706 (select marks 7) ⟨6239623836464710134137,6239627167731743396528,24694274588560,24694288952035,Data.p0658,true⟩) 6241931202014743521189 6241934534661239848634 24694680834600 24694695202171 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2706 ⟨6239623836464710134137,6239627167731743396528,24694274588560,24694288952035,Data.p0658,true⟩) 6241931202014743521189 6241934534661239848634 24694680834600 24694695202171 = true :=
  finish (i:=2706) mask leaf

end Psi094.Range34.Chunks.C0658
