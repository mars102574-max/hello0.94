import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1105
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3391094784
theorem step0 : Link 3391094784 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3391094784 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3391094784 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3391094784 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3391094784 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1617 (select marks 3) ⟨3728526315687842966632,3728528233546743227506,24128139860955,24128149763886,p1105,true⟩) 3730821489047279195900 3730823408112240590008 24128819618514 24128829525541 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1617 ⟨3728526315687842966632,3728528233546743227506,24128139860955,24128149763886,p1105,true⟩) 3730821489047279195900 3730823408112240590008 24128819618514 24128829525541 = true :=
  Parallel.done (i:=1617) mask leaf

end Psi094.Range32.Chunks.C1105
