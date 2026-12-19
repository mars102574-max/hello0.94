import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0708
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5779750912
theorem step0 : Link 5779750912 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5779750912 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5779750912 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5779750912 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5779750912 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5779750912 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5779750912 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5779750912 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5779750912 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2756 (select marks 7) ⟨6354923191108214390704,6354926591904756254339,24714405228345,24714419796620,Data.p0708,true⟩) 6357223441185279323317 6357226843374345953947 24714804105464 24714818677835 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2756 ⟨6354923191108214390704,6354926591904756254339,24714405228345,24714419796620,Data.p0708,true⟩) 6357223441185279323317 6357226843374345953947 24714804105464 24714818677835 = true :=
  finish (i:=2756) mask leaf

end Psi094.Range34.Chunks.C0708
