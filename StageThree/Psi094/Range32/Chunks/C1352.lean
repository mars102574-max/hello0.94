import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1352
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3909091328
theorem step0 : Link 3909091328 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3909091328 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3909091328 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3909091328 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3909091328 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1864 (select marks 3) ⟨4298121496768424097861,4298123727149239981146,24284437198654,24284448113297,p1352,true⟩) 4300425632014170042222 4300427863859818911990 24285026904834 24285037823573 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1864 ⟨4298121496768424097861,4298123727149239981146,24284437198654,24284448113297,p1352,true⟩) 4300425632014170042222 4300427863859818911990 24285026904834 24285037823573 = true :=
  Parallel.done (i:=1864) mask leaf

end Psi094.Range32.Chunks.C1352
