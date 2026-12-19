import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1046
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3267362816
theorem step0 : Link 3267362816 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3267362816 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3267362816 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3267362816 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3267362816 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1558 (select marks 3) ⟨3592491052792713993499,3592492901901653116363,24087271555606,24087281216873,p1046,true⟩) 3594792829981758640364 3594794680333607732962 24087977046795 24087986712158 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1558 ⟨3592491052792713993499,3592492901901653116363,24087271555606,24087281216873,p1046,true⟩) 3594792829981758640364 3594794680333607732962 24087977046795 24087986712158 = true :=
  Parallel.done (i:=1558) mask leaf

end Psi094.Range32.Chunks.C1046
