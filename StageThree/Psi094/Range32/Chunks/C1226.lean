import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1226
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3644850176
theorem step0 : Link 3644850176 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3644850176 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3644850176 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3644850176 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3644850176 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1738 (select marks 3) ⟨4007569976056671661117,4007572041222106182933,24207483023035,24207493421582,p1226,true⟩) 4009880271464048380927 4009882337958106371524 24208115469118 24208125871761 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1738 ⟨4007569976056671661117,4007572041222106182933,24207483023035,24207493421582,p1226,true⟩) 4009880271464048380927 4009882337958106371524 24208115469118 24208125871761 = true :=
  Parallel.done (i:=1738) mask leaf

end Psi094.Range32.Chunks.C1226
