import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1139
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3462397952
theorem step0 : Link 3462397952 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3462397952 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3462397952 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3462397952 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3462397952 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1651 (select marks 3) ⟨3806930333854043035734,3806932291516615015110,24151019061198,24151029103393,p1139,true⟩) 3809247124735825651124 3809249083424290558439 24151684824297 24151694870588 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1651 ⟨3806930333854043035734,3806932291516615015110,24151019061198,24151029103393,p1139,true⟩) 3809247124735825651124 3809249083424290558439 24151684824297 24151694870588 = true :=
  Parallel.done (i:=1651) mask leaf

end Psi094.Range32.Chunks.C1139
