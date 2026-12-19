import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1490
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4198498304
theorem step0 : Link 4198498304 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4198498304 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4198498304 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4198498304 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4198498304 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2002 (select marks 3) ⟨4616275256350921245631,4616277684288763485980,24362966145832,24362977625723,p1490,true⟩) 4618581224794386170304 4618583654121079926164 24363515212894 24363526696881 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2002 ⟨4616275256350921245631,4616277684288763485980,24362966145832,24362977625723,p1490,true⟩) 4618581224794386170304 4618583654121079926164 24363515212894 24363526696881 = true :=
  Parallel.done (i:=2002) mask leaf

end Psi094.Range32.Chunks.C1490
