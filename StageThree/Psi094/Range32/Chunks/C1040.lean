import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1040
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3254779904
theorem step0 : Link 3254779904 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3254779904 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3254779904 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3254779904 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3254779904 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1552 (select marks 3) ⟨3578661502084690224706,3578663344169852485658,24083029075780,24083038712471,p1040,true⟩) 3580967787003087919552 3580969630160514413099 24083737293515 24083746934302 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1552 ⟨3578661502084690224706,3578663344169852485658,24083029075780,24083038712471,p1040,true⟩) 3580967787003087919552 3580969630160514413099 24083737293515 24083746934302 = true :=
  Parallel.done (i:=1552) mask leaf

end Psi094.Range32.Chunks.C1040
