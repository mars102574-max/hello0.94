import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1082
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3342860288
theorem step0 : Link 3342860288 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3342860288 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3342860288 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3342860288 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3342860288 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1594 (select marks 3) ⟨3675495219203015599724,3675497109750740392075,24112388311215,24112398119938,p1082,true⟩) 3677800143203252835704 3677802034847193725137 24113077874036 24113087686855 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1594 ⟨3675495219203015599724,3675497109750740392075,24112388311215,24112398119938,p1082,true⟩) 3677800143203252835704 3677802034847193725137 24113077874036 24113087686855 = true :=
  Parallel.done (i:=1594) mask leaf

end Psi094.Range32.Chunks.C1082
