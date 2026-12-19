import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1239
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3672113152
theorem step0 : Link 3672113152 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3672113152 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3672113152 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3672113152 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3672113152 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1751 (select marks 3) ⟨4037548747149232928857,4037550828090620208045,24215676581788,24215687033583,p1239,true⟩) 4039853766148149189125 4039855848590635796631 24216304333706 24216314789597 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1751 ⟨4037548747149232928857,4037550828090620208045,24215676581788,24215687033583,p1239,true⟩) 4039853766148149189125 4039855848590635796631 24216304333706 24216314789597 = true :=
  Parallel.done (i:=1751) mask leaf

end Psi094.Range32.Chunks.C1239
