import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1185
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3558866944
theorem step0 : Link 3558866944 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3558866944 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3558866944 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3558866944 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3558866944 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1697 (select marks 3) ⟨3913026160373656280225,3913028174765899465449,24181234434809,24181244665420,p1185,true⟩) 3915330372414159213836 3915332388340872907750 24181882156533 24181892391240 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1697 ⟨3913026160373656280225,3913028174765899465449,24181234434809,24181244665420,p1185,true⟩) 3915330372414159213836 3915332388340872907750 24181882156533 24181892391240 = true :=
  Parallel.done (i:=1697) mask leaf

end Psi094.Range32.Chunks.C1185
