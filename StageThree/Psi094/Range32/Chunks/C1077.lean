import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1077
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3332374528
theorem step0 : Link 3332374528 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3332374528 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3332374528 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3332374528 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3332374528 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1589 (select marks 3) ⟨3663974265622596335481,3663976150140939429366,24108933995175,24108943783418,p1077,true⟩) 3666279076476947698340 3666280962273567178554 24109625727123 24109635519462 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1589 ⟨3663974265622596335481,3663976150140939429366,24108933995175,24108943783418,p1077,true⟩) 3666279076476947698340 3666280962273567178554 24109625727123 24109635519462 = true :=
  Parallel.done (i:=1589) mask leaf

end Psi094.Range32.Chunks.C1077
