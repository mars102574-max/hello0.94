import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1137
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3458203648
theorem step0 : Link 3458203648 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3458203648 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3458203648 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3458203648 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3458203648 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1649 (select marks 3) ⟨3802318787735165730529,3802320743246678746466,24149686324389,24149696358392,p1137,true⟩) 3804621105716920187203 3804623062247267940260 24150352894723 24150362932822 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1649 ⟨3802318787735165730529,3802320743246678746466,24149686324389,24149696358392,p1137,true⟩) 3804621105716920187203 3804623062247267940260 24150352894723 24150362932822 = true :=
  Parallel.done (i:=1649) mask leaf

end Psi094.Range32.Chunks.C1137
