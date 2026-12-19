import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1071
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3319791616
theorem step0 : Link 3319791616 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3319791616 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3319791616 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3319791616 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3319791616 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1583 (select marks 3) ⟨3650130932635321350846,3650132810129309132600,24104774439505,24104784203172,p1071,true⟩) 3652436515141367805335 3652438393634273181069 24105468792488 24105478560251 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1583 ⟨3650130932635321350846,3650132810129309132600,24104774439505,24104784203172,p1071,true⟩) 3652436515141367805335 3652438393634273181069 24105468792488 24105478560251 = true :=
  Parallel.done (i:=1583) mask leaf

end Psi094.Range32.Chunks.C1071
