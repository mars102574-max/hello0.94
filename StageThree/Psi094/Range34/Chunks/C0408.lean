import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0408
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5150605312
theorem step0 : Link 5150605312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5150605312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5150605312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5150605312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5150605312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5150605312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5150605312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5150605312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5150605312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2456 (select marks 7) ⟨5663141325015029330032,5663144321971490261417,24587691278517,24587704617992,Data.p0408,true⟩) 5665448667197060482758 5665451665446529801713 24588138868817 24588152212388 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2456 ⟨5663141325015029330032,5663144321971490261417,24587691278517,24587704617992,Data.p0408,true⟩) 5665448667197060482758 5665451665446529801713 24588138868817 24588152212388 = true :=
  finish (i:=2456) mask leaf

end Psi094.Range34.Chunks.C0408
