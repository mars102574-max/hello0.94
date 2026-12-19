import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1152
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6710886400
theorem step0 : Link 6710886400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6710886400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6710886400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6710886400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6710886400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6710886400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6710886400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6710886400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6710886400 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3200 (select marks 7) ⟨7378720261504885284062,7378724317727013439253,24878638672758,24878655059657,Data.p1152,true⟩) 7381019735314541487990 7381023793084595459447 24878982213959 24878998604954 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3200 ⟨7378720261504885284062,7378724317727013439253,24878638672758,24878655059657,Data.p1152,true⟩) 7381019735314541487990 7381023793084595459447 24878982213959 24878998604954 = true :=
  finish (i:=3200) mask leaf

end Psi094.Range34.Chunks.C1152
