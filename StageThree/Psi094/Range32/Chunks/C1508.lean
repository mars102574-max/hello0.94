import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1508
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4236247040
theorem step0 : Link 4236247040 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4236247040 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4236247040 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4236247040 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4236247040 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2020 (select marks 3) ⟨4657790247109027476475,4657792701710619487721,24372807644367,24372819197986,p1508,true⟩) 4660095903492169196002 4660098360018421812459 24373351819941 24373363377656 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2020 ⟨4657790247109027476475,4657792701710619487721,24372807644367,24372819197986,p1508,true⟩) 4660095903492169196002 4660098360018421812459 24373351819941 24373363377656 = true :=
  Parallel.done (i:=2020) mask leaf

end Psi094.Range32.Chunks.C1508
