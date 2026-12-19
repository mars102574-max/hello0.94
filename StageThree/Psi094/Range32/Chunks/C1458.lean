import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1458
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4131389440
theorem step0 : Link 4131389440 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4131389440 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4131389440 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4131389440 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4131389440 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1970 (select marks 3) ⟨4542517558263020293828,4542519939700907519850,24345249640651,24345260989470,p1458,true⟩) 4544827315772364397281 4544829698809090154005 24345807624350 24345818977265 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1970 ⟨4542517558263020293828,4542519939700907519850,24345249640651,24345260989470,p1458,true⟩) 4544827315772364397281 4544829698809090154005 24345807624350 24345818977265 = true :=
  Parallel.done (i:=1970) mask leaf

end Psi094.Range32.Chunks.C1458
