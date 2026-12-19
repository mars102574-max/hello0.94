import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1057
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3290431488
theorem step0 : Link 3290431488 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3290431488 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3290431488 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3290431488 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3290431488 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1569 (select marks 3) ⟨3617846387797938418234,3617848249546971001598,24095007172826,24095016879149,p1057,true⟩) 3620150940016879560103 3620152802934555359107 24095707719488 24095717429907 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1569 ⟨3617846387797938418234,3617848249546971001598,24095007172826,24095016879149,p1057,true⟩) 3620150940016879560103 3620152802934555359107 24095707719488 24095717429907 = true :=
  Parallel.done (i:=1569) mask leaf

end Psi094.Range32.Chunks.C1057
