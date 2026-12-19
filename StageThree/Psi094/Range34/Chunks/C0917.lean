import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0917
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6218055680
theorem step0 : Link 6218055680 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6218055680 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6218055680 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6218055680 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6218055680 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6218055680 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6218055680 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6218055680 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6218055680 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2965 (select marks 7) ⟨6836847901859715491685,6836851602377825058127,24794775355847,24794790780186,Data.p0917,true⟩) 6839156374662726906797 6839160076651243155003 24795146121055 24795161549490 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2965 ⟨6836847901859715491685,6836851602377825058127,24794775355847,24794790780186,Data.p0917,true⟩) 6839156374662726906797 6839160076651243155003 24795146121055 24795161549490 = true :=
  finish (i:=2965) mask leaf

end Psi094.Range34.Chunks.C0917
