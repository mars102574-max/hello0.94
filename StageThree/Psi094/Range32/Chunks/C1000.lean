import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1000
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3170893824
theorem step0 : Link 3170893824 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3170893824 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3170893824 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3170893824 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3170893824 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1512 (select marks 3) ⟨3486430878770251445150,3486432675680002023583,24054319662565,24054329135416,p1000,true⟩) 3488736604267861312540 3488738402227103045814 24055046610100 24055056087047 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1512 ⟨3486430878770251445150,3486432675680002023583,24054319662565,24054329135416,p1000,true⟩) 3488736604267861312540 3488738402227103045814 24055046610100 24055056087047 = true :=
  Parallel.done (i:=1512) mask leaf

end Psi094.Range32.Chunks.C1000
