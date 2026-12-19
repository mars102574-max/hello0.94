import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1033
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3240099840
theorem step0 : Link 3240099840 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3240099840 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3240099840 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3240099840 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3240099840 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1545 (select marks 3) ⟨3562515692498722575076,3562517526591078598839,24078058737272,24078068345291,p1033,true⟩) 3564815181006353751712 3564817016245220385005 24078770162740 24078779774855 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1545 ⟨3562515692498722575076,3562517526591078598839,24078058737272,24078068345291,p1033,true⟩) 3564815181006353751712 3564817016245220385005 24078770162740 24078779774855 = true :=
  Parallel.done (i:=1545) mask leaf

end Psi094.Range32.Chunks.C1033
