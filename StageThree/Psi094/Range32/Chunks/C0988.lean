import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0988
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3145728000
theorem step0 : Link 3145728000 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3145728000 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3145728000 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3145728000 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3145728000 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1500 (select marks 3) ⟨3458746063597558549509,3458747847305269134149,24045558595261,24045568018960,p0988,true⟩) 3461058319651489577404 3461060104616752163853 24046291356462 24046300784257 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1500 ⟨3458746063597558549509,3458747847305269134149,24045558595261,24045568018960,p0988,true⟩) 3461058319651489577404 3461060104616752163853 24046291356462 24046300784257 = true :=
  Parallel.done (i:=1500) mask leaf

end Psi094.Range32.Chunks.C0988
