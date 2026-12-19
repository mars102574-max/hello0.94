import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1449
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4112515072
theorem step0 : Link 4112515072 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4112515072 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4112515072 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4112515072 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4112515072 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1961 (select marks 3) ⟨4521741754295670044850,4521744123037702020138,24340215003597,24340226315552,p1449,true⟩) 4524047699764807664427 4524050069630554095340 24340775547525 24340786863576 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1961 ⟨4521741754295670044850,4521744123037702020138,24340215003597,24340226315552,p1449,true⟩) 4524047699764807664427 4524050069630554095340 24340775547525 24340786863576 = true :=
  Parallel.done (i:=1961) mask leaf

end Psi094.Range32.Chunks.C1449
