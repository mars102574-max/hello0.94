import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1885
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8248098816
theorem step0 : Link 8248098816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8248098816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8248098816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8248098816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8248098816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8248098816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8248098816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8248098816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8248098816 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8248098816 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8248098816 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3933 (select marks 9) ⟨9068890054759116792587,9068895346506719562439,25105412952022,25105432341289,Data.p1885,true⟩) 9071189773598357269647 9071195067159412169605 25105692474509 25105711867872 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3933 ⟨9068890054759116792587,9068895346506719562439,25105412952022,25105432341289,Data.p1885,true⟩) 9071189773598357269647 9071195067159412169605 25105692474509 25105711867872 = true :=
  finish (i:=3933) mask leaf

end Psi094.Range34.Chunks.C1885
