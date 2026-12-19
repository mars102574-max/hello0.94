import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1036
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3246391296
theorem step0 : Link 3246391296 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3246391296 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3246391296 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3246391296 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3246391296 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1548 (select marks 3) ⟨3569430832036866859920,3569432669578306231364,24080191634190,24080201254497,p1036,true⟩) 3571740393187328706304 3571742231975176814546 24080901681360 24080911305763 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1548 ⟨3569430832036866859920,3569432669578306231364,24080191634190,24080201254497,p1036,true⟩) 3571740393187328706304 3571742231975176814546 24080901681360 24080911305763 = true :=
  Parallel.done (i:=1548) mask leaf

end Psi094.Range32.Chunks.C1036
