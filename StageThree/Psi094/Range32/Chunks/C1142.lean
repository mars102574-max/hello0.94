import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1142
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3468689408
theorem step0 : Link 3468689408 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3468689408 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3468689408 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3468689408 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3468689408 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1654 (select marks 3) ⟨3813850792000143245344,3813852752839110399212,24153015142331,24153025196814,p1142,true⟩) 3816160612575306606737 3816162574994396100128 24153679698241 24153689756820 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1654 ⟨3813850792000143245344,3813852752839110399212,24153015142331,24153025196814,p1142,true⟩) 3816160612575306606737 3816162574994396100128 24153679698241 24153689756820 = true :=
  Parallel.done (i:=1654) mask leaf

end Psi094.Range32.Chunks.C1142
