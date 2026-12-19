import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1021
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3214934016
theorem step0 : Link 3214934016 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3214934016 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3214934016 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3214934016 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3214934016 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1533 (select marks 3) ⟨3534855620347183937484,3534857440714098799049,24069485531728,24069495090595,p1021,true⟩) 3537161980733730157705 3537163802318797678194 24070202524287 24070212087250 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1533 ⟨3534855620347183937484,3534857440714098799049,24069485531728,24069495090595,p1021,true⟩) 3537161980733730157705 3537163802318797678194 24070202524287 24070212087250 = true :=
  Parallel.done (i:=1533) mask leaf

end Psi094.Range32.Chunks.C1021
