import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1200
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3590324224
theorem step0 : Link 3590324224 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3590324224 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3590324224 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3590324224 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3590324224 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1712 (select marks 3) ⟨3947607676832547650945,3947609709469643595042,24190910421970,24190920714021,p1200,true⟩) 3949905311488133791188 3949907345421839799449 24191552470197 24191562766344 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1712 ⟨3947607676832547650945,3947609709469643595042,24190910421970,24190920714021,p1200,true⟩) 3949905311488133791188 3949907345421839799449 24191552470197 24191562766344 = true :=
  Parallel.done (i:=1712) mask leaf

end Psi094.Range32.Chunks.C1200
