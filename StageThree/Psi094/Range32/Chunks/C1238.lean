import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1238
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3670016000
theorem step0 : Link 3670016000 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3670016000 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3670016000 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3670016000 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3670016000 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1750 (select marks 3) ⟨4035240551037934722344,4035242630781961235422,24215048471259,24215058918958,p1238,true⟩) 4037548747149232928857 4037550828090620208045 24215676581788 24215687033583 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1750 ⟨4035240551037934722344,4035242630781961235422,24215048471259,24215058918958,p1238,true⟩) 4037548747149232928857 4037550828090620208045 24215676581788 24215687033583 = true :=
  Parallel.done (i:=1750) mask leaf

end Psi094.Range32.Chunks.C1238
