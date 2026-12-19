import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1333
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3869245440
theorem step0 : Link 3869245440 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3869245440 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3869245440 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3869245440 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3869245440 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1845 (select marks 3) ⟨4254306787894541475015,4254308993005700886710,24273172265258,24273183102077,p1333,true⟩) 4256607973301857720067 4256610180033369204452 24273768042679 24273778883594 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1845 ⟨4254306787894541475015,4254308993005700886710,24273172265258,24273183102077,p1333,true⟩) 4256607973301857720067 4256610180033369204452 24273768042679 24273778883594 = true :=
  Parallel.done (i:=1845) mask leaf

end Psi094.Range32.Chunks.C1333
