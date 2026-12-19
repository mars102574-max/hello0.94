import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1353
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3911188480
theorem step0 : Link 3911188480 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3911188480 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3911188480 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3911188480 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3911188480 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1865 (select marks 3) ⟨4300425632014170042222,4300427863859818911990,24285026904834,24285037823573,p1353,true⟩) 4302725391129048184047 4302727624250909615793 24285616294899 24285627217734 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1865 ⟨4300425632014170042222,4300427863859818911990,24285026904834,24285037823573,p1353,true⟩) 4302725391129048184047 4302727624250909615793 24285616294899 24285627217734 = true :=
  Parallel.done (i:=1865) mask leaf

end Psi094.Range32.Chunks.C1353
