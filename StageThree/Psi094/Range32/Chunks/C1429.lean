import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1429
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4070572032
theorem step0 : Link 4070572032 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4070572032 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4070572032 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4070572032 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4070572032 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1941 (select marks 3) ⟨4475636406313283979039,4475638746736881846268,24328943691060,24328954921095,p1429,true⟩) 4477936466890827601735 4477938808871100551684 24329510009350 24329521243481 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1941 ⟨4475636406313283979039,4475638746736881846268,24328943691060,24328954921095,p1429,true⟩) 4477936466890827601735 4477938808871100551684 24329510009350 24329521243481 = true :=
  Parallel.done (i:=1941) mask leaf

end Psi094.Range32.Chunks.C1429
