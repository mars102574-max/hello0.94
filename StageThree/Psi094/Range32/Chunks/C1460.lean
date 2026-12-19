import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1460
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4135583744
theorem step0 : Link 4135583744 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4135583744 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4135583744 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4135583744 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4135583744 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1972 (select marks 3) ⟨4547134521114087209694,4547136905749994931358,24346365325023,24346376682034,p1460,true⟩) 4549434536295395165132 4549436922292067979776 24346922742957 24346934104064 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1972 ⟨4547134521114087209694,4547136905749994931358,24346365325023,24346376682034,p1460,true⟩) 4549434536295395165132 4549436922292067979776 24346922742957 24346934104064 = true :=
  Parallel.done (i:=1972) mask leaf

end Psi094.Range32.Chunks.C1460
