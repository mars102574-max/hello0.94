import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0309
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4942987264
theorem step0 : Link 4942987264 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4942987264 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4942987264 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4942987264 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4942987264 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4942987264 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4942987264 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4942987264 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4942987264 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2357 (select marks 7) ⟨5434872324773453267474,5434875195337758391155,24542452791589,24542465725560,Data.p0309,true⟩) 5437174121889636567866 5437176993709897788310 24542919177944 24542932116011 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2357 ⟨5434872324773453267474,5434875195337758391155,24542452791589,24542465725560,Data.p0309,true⟩) 5437174121889636567866 5437176993709897788310 24542919177944 24542932116011 = true :=
  finish (i:=2357) mask leaf

end Psi094.Range34.Chunks.C0309
