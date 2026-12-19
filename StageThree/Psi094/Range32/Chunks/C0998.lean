import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0998
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3166699520
theorem step0 : Link 3166699520 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3166699520 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3166699520 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3166699520 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3166699520 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1510 (select marks 3) ⟨3481822390936091812006,3481824185822458523682,24052864324013,24052873788672,p0998,true⟩) 3484125968621101500153 3484127764482173219865 24053592234080 24053601702835 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1510 ⟨3481822390936091812006,3481824185822458523682,24052864324013,24052873788672,p0998,true⟩) 3484125968621101500153 3484127764482173219865 24053592234080 24053601702835 = true :=
  Parallel.done (i:=1510) mask leaf

end Psi094.Range32.Chunks.C0998
