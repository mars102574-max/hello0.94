import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1532
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4286578688
theorem step0 : Link 4286578688 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4286578688 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4286578688 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4286578688 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4286578688 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2044 (select marks 3) ⟨4713143920342379650083,4713146412388712300308,24385794094832,24385805746755,p1532,true⟩) 4715443391843656195207 4715445885311380680333 24386331882389 24386343538408 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2044 ⟨4713143920342379650083,4713146412388712300308,24385794094832,24385805746755,p1532,true⟩) 4715443391843656195207 4715445885311380680333 24386331882389 24386343538408 = true :=
  Parallel.done (i:=2044) mask leaf

end Psi094.Range32.Chunks.C1532
