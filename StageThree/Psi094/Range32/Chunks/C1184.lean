import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1184
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3556769792
theorem step0 : Link 3556769792 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3556769792 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3556769792 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3556769792 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3556769792 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1696 (select marks 3) ⟨3910721296476501054864,3910723309708936995612,24180586331281,24180596557796,p1184,true⟩) 3913026160373656280225 3913028174765899465449 24181234434809 24181244665420 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1696 ⟨3910721296476501054864,3910723309708936995612,24180586331281,24180596557796,p1184,true⟩) 3913026160373656280225 3913028174765899465449 24181234434809 24181244665420 = true :=
  Parallel.done (i:=1696) mask leaf

end Psi094.Range32.Chunks.C1184
