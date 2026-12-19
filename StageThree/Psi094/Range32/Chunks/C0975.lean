import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0975
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3118465024
theorem step0 : Link 3118465024 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3118465024 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3118465024 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3118465024 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3118465024 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1487 (select marks 3) ⟨3428772166467346540031,3428773936183625310097,24035987991725,24035997362176,p0975,true⟩) 3431078971664391023844 3431080742417097841786 24036727156915 24036736531462 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1487 ⟨3428772166467346540031,3428773936183625310097,24035987991725,24035997362176,p0975,true⟩) 3431078971664391023844 3431080742417097841786 24036727156915 24036736531462 = true :=
  Parallel.done (i:=1487) mask leaf

end Psi094.Range32.Chunks.C0975
