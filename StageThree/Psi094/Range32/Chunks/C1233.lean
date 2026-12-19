import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1233
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3659530240
theorem step0 : Link 3659530240 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3659530240 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3659530240 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3659530240 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3659530240 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1745 (select marks 3) ⟨4023708992063527379712,4023711065837191438430,24211902525015,24211912952234,p1233,true⟩) 4026012711793610342232 4026014786900258254091 24212532434781 24212542866096 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1745 ⟨4023708992063527379712,4023711065837191438430,24211902525015,24211912952234,p1233,true⟩) 4026012711793610342232 4026014786900258254091 24212532434781 24212542866096 = true :=
  Parallel.done (i:=1745) mask leaf

end Psi094.Range32.Chunks.C1233
