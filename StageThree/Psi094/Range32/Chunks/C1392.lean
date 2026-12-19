import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1392
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3992977408
theorem step0 : Link 3992977408 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3992977408 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3992977408 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3992977408 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3992977408 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1904 (select marks 3) ⟨4390329562222458921048,4390331847711708213043,24307782175192,24307793253675,p1392,true⟩) 4392635620103041608154 4392637907105816029614 24308359495780 24308370578359 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1904 ⟨4390329562222458921048,4390331847711708213043,24307782175192,24307793253675,p1392,true⟩) 4392635620103041608154 4392637907105816029614 24308359495780 24308370578359 = true :=
  Parallel.done (i:=1904) mask leaf

end Psi094.Range32.Chunks.C1392
