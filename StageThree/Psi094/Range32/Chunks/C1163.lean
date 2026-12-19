import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1163
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3512729600
theorem step0 : Link 3512729600 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3512729600 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3512729600 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3512729600 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3512729600 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1675 (select marks 3) ⟨3862288201385080281130,3862290188686872893805,24166887156582,24166897297081,p1163,true⟩) 3864594623644822974151 3864596612211203351920 24167543383195 24167553527790 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1675 ⟨3862288201385080281130,3862290188686872893805,24166887156582,24166897297081,p1163,true⟩) 3864594623644822974151 3864596612211203351920 24167543383195 24167553527790 = true :=
  Parallel.done (i:=1675) mask leaf

end Psi094.Range32.Chunks.C1163
