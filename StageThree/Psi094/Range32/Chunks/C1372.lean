import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1372
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3951034368
theorem step0 : Link 3951034368 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3951034368 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3951034368 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3951034368 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3951034368 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1884 (select marks 3) ⟨4344228197994731779679,4344230455628424224347,24296171644248,24296182640811,p1372,true⟩) 4346530882925064143508 4346533142242222168354 24296755091906 24296766092565 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1884 ⟨4344228197994731779679,4344230455628424224347,24296171644248,24296182640811,p1372,true⟩) 4346530882925064143508 4346533142242222168354 24296755091906 24296766092565 = true :=
  Parallel.done (i:=1884) mask leaf

end Psi094.Range32.Chunks.C1372
