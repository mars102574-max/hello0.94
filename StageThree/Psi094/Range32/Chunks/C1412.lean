import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1412
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4034920448
theorem step0 : Link 4034920448 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4034920448 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4034920448 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4034920448 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4034920448 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1924 (select marks 3) ⟨4436437516280653879700,4436439830817158514387,24319271381188,24319282541591,p1412,true⟩) 4438747411926666920876 4438749728003374112201 24319842702052 24319853866551 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1924 ⟨4436437516280653879700,4436439830817158514387,24319271381188,24319282541591,p1412,true⟩) 4438747411926666920876 4438749728003374112201 24319842702052 24319853866551 = true :=
  Parallel.done (i:=1924) mask leaf

end Psi094.Range32.Chunks.C1412
