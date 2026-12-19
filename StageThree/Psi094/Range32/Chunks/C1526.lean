import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1526
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4273995776
theorem step0 : Link 4273995776 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4273995776 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4273995776 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4273995776 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4273995776 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2038 (select marks 3) ⟨4699289233715521807882,4699291716410851157136,24382561833806,24382573461153,p1526,true⟩) 4701601542860658976497 4701604026978504213493 24383101204271 24383112835714 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2038 ⟨4699289233715521807882,4699291716410851157136,24382561833806,24382573461153,p1526,true⟩) 4701601542860658976497 4701604026978504213493 24383101204271 24383112835714 = true :=
  Parallel.done (i:=2038) mask leaf

end Psi094.Range32.Chunks.C1526
