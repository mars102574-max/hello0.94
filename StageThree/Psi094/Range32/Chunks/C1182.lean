import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1182
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3552575488
theorem step0 : Link 3552575488 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3552575488 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3552575488 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3552575488 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3552575488 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1694 (select marks 3) ⟨3906103835405277445428,3906105845944828972103,24179288977023,24179299195346,p1182,true⟩) 3908412661914726294302 3908414673862322459772 24179937845503 24179948067922 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1694 ⟨3906103835405277445428,3906105845944828972103,24179288977023,24179299195346,p1182,true⟩) 3908412661914726294302 3908414673862322459772 24179937845503 24179948067922 = true :=
  Parallel.done (i:=1694) mask leaf

end Psi094.Range32.Chunks.C1182
