import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0326
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4978638848
theorem step0 : Link 4978638848 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4978638848 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4978638848 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4978638848 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4978638848 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4978638848 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4978638848 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4978638848 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4978638848 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2374 (select marks 7) ⟨5474072975818409958385,5474075867818842138187,24550354579389,24550367582992,Data.p0326,true⟩) 5476375256132918388585 5476378149395393033203 24550817626682 24550830634381 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2374 ⟨5474072975818409958385,5474075867818842138187,24550354579389,24550367582992,Data.p0326,true⟩) 5476375256132918388585 5476378149395393033203 24550817626682 24550830634381 = true :=
  finish (i:=2374) mask leaf

end Psi094.Range34.Chunks.C0326
