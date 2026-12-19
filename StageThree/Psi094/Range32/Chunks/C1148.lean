import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1148
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3481272320
theorem step0 : Link 3481272320 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3481272320 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3481272320 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3481272320 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3481272320 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1660 (select marks 3) ⟨3827688844950438741048,3827690813382001475675,24156996466089,24157006545148,p1148,true⟩) 3829992632520156303279 3829994602200900113061 24157658620701 24157668703856 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1660 ⟨3827688844950438741048,3827690813382001475675,24156996466089,24157006545148,p1148,true⟩) 3829992632520156303279 3829994602200900113061 24157658620701 24157668703856 = true :=
  Parallel.done (i:=1660) mask leaf

end Psi094.Range32.Chunks.C1148
