import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1347
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3898605568
theorem step0 : Link 3898605568 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3898605568 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3898605568 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3898605568 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3898605568 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1859 (select marks 3) ⟨4286582792558875168621,4286585015997046023719,24281483914169,24281494808332,p1347,true⟩) 4288885457993354558831 4288887682519582919685 24282075206013 24282086104272 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1859 ⟨4286582792558875168621,4286585015997046023719,24281483914169,24281494808332,p1347,true⟩) 4288885457993354558831 4288887682519582919685 24282075206013 24282086104272 = true :=
  Parallel.done (i:=1859) mask leaf

end Psi094.Range32.Chunks.C1347
