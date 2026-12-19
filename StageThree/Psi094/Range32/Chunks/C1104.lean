import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1104
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3388997632
theorem step0 : Link 3388997632 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3388997632 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3388997632 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3388997632 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3388997632 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1616 (select marks 3) ⟨3726212447765080096401,3726214364310370890770,24127459682884,24127469581719,p1104,true⟩) 3728526315687842966632 3728528233546743227506 24128139860955 24128149763886 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1616 ⟨3726212447765080096401,3726214364310370890770,24127459682884,24127469581719,p1104,true⟩) 3728526315687842966632 3728528233546743227506 24128139860955 24128149763886 = true :=
  Parallel.done (i:=1616) mask leaf

end Psi094.Range32.Chunks.C1104
