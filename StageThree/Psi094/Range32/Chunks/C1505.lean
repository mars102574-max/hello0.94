import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1505
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4229955584
theorem step0 : Link 4229955584 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4229955584 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4229955584 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4229955584 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4229955584 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2017 (select marks 3) ⟨4650873415602672591246,4650875865998134577446,24371173499817,24371185041148,p1505,true⟩) 4653177577236113154833 4653180029032263593628 24371718484575 24371730030002 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2017 ⟨4650873415602672591246,4650875865998134577446,24371173499817,24371185041148,p1505,true⟩) 4653177577236113154833 4653180029032263593628 24371718484575 24371730030002 = true :=
  Parallel.done (i:=2017) mask leaf

end Psi094.Range32.Chunks.C1505
