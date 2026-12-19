import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1519
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4259315712
theorem step0 : Link 4259315712 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4259315712 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4259315712 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4259315712 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4259315712 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2031 (select marks 3) ⟨4683146077184727248164,4683148549134011426405,24378778813714,24378790412389,p1519,true⟩) 4685452050574543883385 4685454524234846164695 24379320042715 24379331645486 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2031 ⟨4683146077184727248164,4683148549134011426405,24378778813714,24378790412389,p1519,true⟩) 4685452050574543883385 4685454524234846164695 24379320042715 24379331645486 = true :=
  Parallel.done (i:=2031) mask leaf

end Psi094.Range32.Chunks.C1519
