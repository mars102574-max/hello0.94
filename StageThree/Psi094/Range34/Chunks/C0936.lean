import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0936
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6257901568
theorem step0 : Link 6257901568 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6257901568 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6257901568 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6257901568 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6257901568 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6257901568 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6257901568 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6257901568 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6257901568 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2984 (select marks 7) ⟨6880653219516782012539,6880656947996450503043,24801798603689,24801814105852,Data.p0936,true⟩) 6882958427387754947053 6882962157342391493555 24802167008502 24802182514761 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2984 ⟨6880653219516782012539,6880656947996450503043,24801798603689,24801814105852,Data.p0936,true⟩) 6882958427387754947053 6882962157342391493555 24802167008502 24802182514761 = true :=
  finish (i:=2984) mask leaf

end Psi094.Range34.Chunks.C0936
