import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1220
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3632267264
theorem step0 : Link 3632267264 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3632267264 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3632267264 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3632267264 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3632267264 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1732 (select marks 3) ⟨3993725351029238770468,3993727408801618620758,24203680687855,24203691061826,p1220,true⟩) 3996032730208638758672 3996034789165661226472 24204315324235 24204325702302 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1732 ⟨3993725351029238770468,3993727408801618620758,24203680687855,24203691061826,p1220,true⟩) 3996032730208638758672 3996034789165661226472 24204315324235 24204325702302 = true :=
  Parallel.done (i:=1732) mask leaf

end Psi094.Range32.Chunks.C1220
