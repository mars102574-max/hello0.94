import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1108
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3397386240
theorem step0 : Link 3397386240 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3397386240 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3397386240 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3397386240 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3397386240 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1620 (select marks 3) ⟨3735438149749745948504,3735440070938730526878,24130177874162,24130187789381,p1108,true⟩) 3737742179808494061622 3737744102007665665383 24130856373303 24130866292618 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1620 ⟨3735438149749745948504,3735440070938730526878,24130177874162,24130187789381,p1108,true⟩) 3737742179808494061622 3737744102007665665383 24130856373303 24130866292618 = true :=
  Parallel.done (i:=1620) mask leaf

end Psi094.Range32.Chunks.C1108
