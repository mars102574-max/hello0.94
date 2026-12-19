import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1183
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3554672640
theorem step0 : Link 3554672640 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3554672640 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3554672640 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3554672640 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3554672640 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1695 (select marks 3) ⟨3908412661914726294302,3908414673862322459772,24179937845503,24179948067922,p1183,true⟩) 3910721296476501054864 3910723309708936995612 24180586331281 24180596557796 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1695 ⟨3908412661914726294302,3908414673862322459772,24179937845503,24179948067922,p1183,true⟩) 3910721296476501054864 3910723309708936995612 24180586331281 24180596557796 = true :=
  Parallel.done (i:=1695) mask leaf

end Psi094.Range32.Chunks.C1183
