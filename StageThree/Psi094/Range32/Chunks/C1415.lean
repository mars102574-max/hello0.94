import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1415
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4041211904
theorem step0 : Link 4041211904 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4041211904 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4041211904 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4041211904 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4041211904 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1927 (select marks 3) ⟨4443351873989381601315,4443354192714231728150,24320984453944,24320995626635,p1415,true⟩) 4445662029550095150869 4445664349819173729847 24321554885590 24321566062377 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1927 ⟨4443351873989381601315,4443354192714231728150,24320984453944,24320995626635,p1415,true⟩) 4445662029550095150869 4445664349819173729847 24321554885590 24321566062377 = true :=
  Parallel.done (i:=1927) mask leaf

end Psi094.Range32.Chunks.C1415
