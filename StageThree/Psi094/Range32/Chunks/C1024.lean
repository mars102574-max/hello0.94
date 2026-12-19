import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1024
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3221225472
theorem step0 : Link 3221225472 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3221225472 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3221225472 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3221225472 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3221225472 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1536 (select marks 3) ⟨3541766229894901556155,3541768053679860642494,24071635108281,24071644679436,p1024,true⟩) 3544072206401770822017 3544074031328984415506 24072350700930 24072360276181 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1536 ⟨3541766229894901556155,3541768053679860642494,24071635108281,24071644679436,p1024,true⟩) 3544072206401770822017 3544074031328984415506 24072350700930 24072360276181 = true :=
  Parallel.done (i:=1536) mask leaf

end Psi094.Range32.Chunks.C1024
