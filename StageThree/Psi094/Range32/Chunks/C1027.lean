import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1027
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3227516928
theorem step0 : Link 3227516928 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3227516928 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3227516928 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3227516928 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3227516928 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1539 (select marks 3) ⟨3548680705705638737511,3548682532918139867948,24073780490518,24073790073961,p1027,true⟩) 3550985792212820137473 3550987620649274678875 24074494688684 24074504276223 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1539 ⟨3548680705705638737511,3548682532918139867948,24073780490518,24073790073961,p1027,true⟩) 3550985792212820137473 3550987620649274678875 24074494688684 24074504276223 = true :=
  Parallel.done (i:=1539) mask leaf

end Psi094.Range32.Chunks.C1027
