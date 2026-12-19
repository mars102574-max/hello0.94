import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1060
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3296722944
theorem step0 : Link 3296722944 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3296722944 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3296722944 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3296722944 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3296722944 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1572 (select marks 3) ⟨3624762895872441416387,3624764761131048424553,24097107475181,24097117193792,p1060,true⟩) 3627066865700811633360 3627068732042249517399 24097806685341 24097816408048 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1572 ⟨3624762895872441416387,3624764761131048424553,24097107475181,24097117193792,p1060,true⟩) 3627066865700811633360 3627068732042249517399 24097806685341 24097816408048 = true :=
  Parallel.done (i:=1572) mask leaf

end Psi094.Range32.Chunks.C1060
