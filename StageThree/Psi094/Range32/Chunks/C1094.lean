import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1094
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3368026112
theorem step0 : Link 3368026112 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3368026112 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3368026112 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3368026112 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3368026112 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1606 (select marks 3) ⟨3703156066406212887398,3703157970720987318561,24120634658881,24120644516756,p1094,true⟩) 3705460206538672095729 3705462112066556433100 24121319070885 24121328932856 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1606 ⟨3703156066406212887398,3703157970720987318561,24120634658881,24120644516756,p1094,true⟩) 3705460206538672095729 3705462112066556433100 24121319070885 24121328932856 = true :=
  Parallel.done (i:=1606) mask leaf

end Psi094.Range32.Chunks.C1094
