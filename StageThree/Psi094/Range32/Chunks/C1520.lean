import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1520
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4261412864
theorem step0 : Link 4261412864 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4261412864 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4261412864 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4261412864 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4261412864 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2032 (select marks 3) ⟨4685452050574543883385,4685454524234846164695,24379320042715,24379331645486,p1520,true⟩) 4687757238117767523730 4687759713458723287710 24379861005425 24379872612292 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2032 ⟨4685452050574543883385,4685454524234846164695,24379320042715,24379331645486,p1520,true⟩) 4687757238117767523730 4687759713458723287710 24379861005425 24379872612292 = true :=
  Parallel.done (i:=2032) mask leaf

end Psi094.Range32.Chunks.C1520
