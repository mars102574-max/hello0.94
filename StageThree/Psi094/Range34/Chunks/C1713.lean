import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1713
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7887388672
theorem step0 : Link 7887388672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7887388672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7887388672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7887388672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7887388672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7887388672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7887388672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7887388672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7887388672 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7887388672 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7887388672 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3761 (select marks 9) ⟨8672227952484049776212,8672232936415425809316,25056245849569,25056264534324,Data.p1713,true⟩) 8674532589292846379932 8674537574986718871105 25056538153745 25056556842596 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3761 ⟨8672227952484049776212,8672232936415425809316,25056245849569,25056264534324,Data.p1713,true⟩) 8674532589292846379932 8674537574986718871105 25056538153745 25056556842596 = true :=
  finish (i:=3761) mask leaf

end Psi094.Range34.Chunks.C1713
