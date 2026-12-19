import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1191
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3571449856
theorem step0 : Link 3571449856 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3571449856 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3571449856 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3571449856 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3571449856 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1703 (select marks 3) ⟨3926863023687314250999,3926865045807816297488,24185115053857,24185125309044,p1191,true⟩) 3929169588774838368604 3929171612187348981255 24185760494192 24185770753475 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1703 ⟨3926863023687314250999,3926865045807816297488,24185115053857,24185125309044,p1191,true⟩) 3929169588774838368604 3929171612187348981255 24185760494192 24185770753475 = true :=
  Parallel.done (i:=1703) mask leaf

end Psi094.Range32.Chunks.C1191
