import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1110
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3401580544
theorem step0 : Link 3401580544 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3401580544 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3401580544 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3401580544 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3401580544 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1622 (select marks 3) ⟨3740047444788443510497,3740049368303283309407,24131534453994,24131544377405,p1110,true⟩) 3742356490937309287930 3742358415567083485545 24132212116760 24132222044267 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1622 ⟨3740047444788443510497,3740049368303283309407,24131534453994,24131544377405,p1110,true⟩) 3742356490937309287930 3742358415567083485545 24132212116760 24132222044267 = true :=
  Parallel.done (i:=1622) mask leaf

end Psi094.Range32.Chunks.C1110
