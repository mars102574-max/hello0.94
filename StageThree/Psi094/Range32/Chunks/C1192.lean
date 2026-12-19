import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1192
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3573547008
theorem step0 : Link 3573547008 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3573547008 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3573547008 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3573547008 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3573547008 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1704 (select marks 3) ⟨3929169588774838368604,3929171612187348981255,24185760494192,24185770753475,p1192,true⟩) 3931466891722516605845 3931468916296662001968 24186405555858 24186415819237 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1704 ⟨3929169588774838368604,3929171612187348981255,24185760494192,24185770753475,p1192,true⟩) 3931466891722516605845 3931468916296662001968 24186405555858 24186415819237 = true :=
  Parallel.done (i:=1704) mask leaf

end Psi094.Range32.Chunks.C1192
