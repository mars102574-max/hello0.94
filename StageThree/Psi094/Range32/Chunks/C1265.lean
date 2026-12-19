import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1265
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3726639104
theorem step0 : Link 3726639104 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3726639104 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3726639104 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3726639104 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3726639104 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1777 (select marks 3) ⟨4097509557345841508124,4097511672460883683223,24231882766754,24231893325045,p1265,true⟩) 4099814450698465248579 4099816567180672684001 24232501336317 24232511898704 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1777 ⟨4097509557345841508124,4097511672460883683223,24231882766754,24231893325045,p1265,true⟩) 4099814450698465248579 4099816567180672684001 24232501336317 24232511898704 = true :=
  Parallel.done (i:=1777) mask leaf

end Psi094.Range32.Chunks.C1265
