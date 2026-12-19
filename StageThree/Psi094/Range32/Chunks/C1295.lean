import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1295
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3789553664
theorem step0 : Link 3789553664 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3789553664 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3789553664 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3789553664 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3789553664 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1807 (select marks 3) ⟨4166688522876217537897,4166690676874167596479,24250290127588,24250300808759,p1295,true⟩) 4168989019048672249584 4168991174280283339867 24250898430396 24250909115663 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1807 ⟨4166688522876217537897,4166690676874167596479,24250290127588,24250300808759,p1295,true⟩) 4168989019048672249584 4168991174280283339867 24250898430396 24250909115663 = true :=
  Parallel.done (i:=1807) mask leaf

end Psi094.Range32.Chunks.C1295
