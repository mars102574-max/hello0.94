import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1343
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3890216960
theorem step0 : Link 3890216960 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3890216960 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3890216960 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3890216960 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3890216960 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1855 (select marks 3) ⟨4277365748001627854074,4277367966352039285906,24279115561805,24279126439584,p1343,true⟩) 4279666671355690246479 4279668890975396390923 24279708128334 24279719010209 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1855 ⟨4277365748001627854074,4277367966352039285906,24279115561805,24279126439584,p1343,true⟩) 4279666671355690246479 4279668890975396390923 24279708128334 24279719010209 = true :=
  Parallel.done (i:=1855) mask leaf

end Psi094.Range32.Chunks.C1343
