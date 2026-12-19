import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1072
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3321888768
theorem step0 : Link 3321888768 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3321888768 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3321888768 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3321888768 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3321888768 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1584 (select marks 3) ⟨3652436515141367805335,3652438393634273181069,24105468792488,24105478560251,p1072,true⟩) 3654747708240046343626 3654749588099853900576 24106162707255 24106172479114 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1584 ⟨3652436515141367805335,3652438393634273181069,24105468792488,24105478560251,p1072,true⟩) 3654747708240046343626 3654749588099853900576 24106162707255 24106172479114 = true :=
  Parallel.done (i:=1584) mask leaf

end Psi094.Range32.Chunks.C1072
