import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1236
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3665821696
theorem step0 : Link 3665821696 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3665821696 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3665821696 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3665821696 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3665821696 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1748 (select marks 3) ⟨4030620318949163507776,4030622396583361346528,24213791172715,24213801612222,p1236,true⟩) 4032937415125053588464 4032939493817188540167 24214420001703 24214430445306 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1748 ⟨4030620318949163507776,4030622396583361346528,24213791172715,24213801612222,p1236,true⟩) 4032937415125053588464 4032939493817188540167 24214420001703 24214430445306 = true :=
  Parallel.done (i:=1748) mask leaf

end Psi094.Range32.Chunks.C1236
