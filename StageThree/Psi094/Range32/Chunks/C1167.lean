import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1167
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3521118208
theorem step0 : Link 3521118208 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3521118208 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3521118208 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3521118208 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3521118208 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1679 (select marks 3) ⟨3871513142250374798895,3871515134024482222642,24169509716332,24169519873215,p1167,true⟩) 3873814594010496071657 3873816587050737899173 24170164380030 24170174541009 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1679 ⟨3871513142250374798895,3871515134024482222642,24169509716332,24169519873215,p1167,true⟩) 3873814594010496071657 3873816587050737899173 24170164380030 24170174541009 = true :=
  Parallel.done (i:=1679) mask leaf

end Psi094.Range32.Chunks.C1167
