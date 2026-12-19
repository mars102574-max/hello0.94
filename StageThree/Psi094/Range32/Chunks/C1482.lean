import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1482
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4181721088
theorem step0 : Link 4181721088 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4181721088 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4181721088 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4181721088 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4181721088 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1994 (select marks 3) ⟨4597826548817907534081,4597828965148113118840,24358563710391,24358575157514,p1482,true⟩) 4600132258871964094814 4600134676830937529181 24359114979789 24359126431008 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1994 ⟨4597826548817907534081,4597828965148113118840,24358563710391,24358575157514,p1482,true⟩) 4600132258871964094814 4600134676830937529181 24359114979789 24359126431008 = true :=
  Parallel.done (i:=1994) mask leaf

end Psi094.Range32.Chunks.C1482
