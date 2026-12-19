import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1294
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3787456512
theorem step0 : Link 3787456512 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3787456512 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3787456512 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3787456512 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3787456512 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1806 (select marks 3) ⟨4164378655435991836515,4164380807685152890253,24249681488050,24249692165125,p1294,true⟩) 4166688522876217537897 4166690676874167596479 24250290127588 24250300808759 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1806 ⟨4164378655435991836515,4164380807685152890253,24249681488050,24249692165125,p1294,true⟩) 4166688522876217537897 4166690676874167596479 24250290127588 24250300808759 = true :=
  Parallel.done (i:=1806) mask leaf

end Psi094.Range32.Chunks.C1294
