import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1266
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3728736256
theorem step0 : Link 3728736256 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3728736256 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3728736256 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3728736256 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3728736256 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1778 (select marks 3) ⟨4099814450698465248579,4099816567180672684001,24232501336317,24232511898704,p1266,true⟩) 4102123667886301551321 4102125785432757381856 24233119558085 24233130124568 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1778 ⟨4099814450698465248579,4099816567180672684001,24232501336317,24232511898704,p1266,true⟩) 4102123667886301551321 4102125785432757381856 24233119558085 24233130124568 = true :=
  Parallel.done (i:=1778) mask leaf

end Psi094.Range32.Chunks.C1266
