import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1432
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4076863488
theorem step0 : Link 4076863488 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4076863488 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4076863488 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4076863488 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4076863488 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1944 (select marks 3) ⟨4482549858541595632460,4482552203450766195488,24330641771594,24330653013917,p1432,true⟩) 4484850042977399207408 4484852389669999156867 24331207216158 24331218462577 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1944 ⟨4482549858541595632460,4482552203450766195488,24330641771594,24330653013917,p1432,true⟩) 4484850042977399207408 4484852389669999156867 24331207216158 24331218462577 = true :=
  Parallel.done (i:=1944) mask leaf

end Psi094.Range32.Chunks.C1432
