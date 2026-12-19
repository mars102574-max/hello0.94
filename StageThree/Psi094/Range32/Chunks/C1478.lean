import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1478
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4173332480
theorem step0 : Link 4173332480 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4173332480 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4173332480 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4173332480 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4173332480 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1990 (select marks 3) ⟨4588610746281755244240,4588613156359528686310,24356355864675,24356367295414,p1478,true⟩) 4590914323224882334537 4590916734925199853305 24356908241880 24356919676715 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1990 ⟨4588610746281755244240,4588613156359528686310,24356355864675,24356367295414,p1478,true⟩) 4590914323224882334537 4590916734925199853305 24356908241880 24356919676715 = true :=
  Parallel.done (i:=1990) mask leaf

end Psi094.Range32.Chunks.C1478
