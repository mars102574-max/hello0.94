import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1396
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4001366016
theorem step0 : Link 4001366016 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4001366016 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4001366016 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4001366016 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4001366016 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1908 (select marks 3) ⟨4399558048243495534596,4399560339180439844452,24310089640950,24310100735817,p1396,true⟩) 4401868506513963038910 4401870798559028594655 24310665751535 24310676850498 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1908 ⟨4399558048243495534596,4399560339180439844452,24310089640950,24310100735817,p1396,true⟩) 4401868506513963038910 4401870798559028594655 24310665751535 24310676850498 = true :=
  Parallel.done (i:=1908) mask leaf

end Psi094.Range32.Chunks.C1396
