import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1136
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3456106496
theorem step0 : Link 3456106496 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3456106496 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3456106496 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3456106496 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3456106496 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1648 (select marks 3) ⟨3800013913235054017634,3800015867617627784000,24149019349703,24149029379610,p1136,true⟩) 3802318787735165730529 3802320743246678746466 24149686324389 24149696358392 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1648 ⟨3800013913235054017634,3800015867617627784000,24149019349703,24149029379610,p1136,true⟩) 3802318787735165730529 3802320743246678746466 24149686324389 24149696358392 = true :=
  Parallel.done (i:=1648) mask leaf

end Psi094.Range32.Chunks.C1136
