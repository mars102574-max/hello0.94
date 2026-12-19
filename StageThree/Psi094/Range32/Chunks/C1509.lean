import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1509
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4238344192
theorem step0 : Link 4238344192 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4238344192 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4238344192 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4238344192 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4238344192 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2021 (select marks 3) ⟨4660095903492169196002,4660098360018421812459,24373351819941,24373363377656,p1509,true⟩) 4662397858090375341464 4662400316019435638399 24373895726318 24373907288129 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2021 ⟨4660095903492169196002,4660098360018421812459,24373351819941,24373363377656,p1509,true⟩) 4662397858090375341464 4662400316019435638399 24373895726318 24373907288129 = true :=
  Parallel.done (i:=2021) mask leaf

end Psi094.Range32.Chunks.C1509
