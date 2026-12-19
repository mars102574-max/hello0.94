import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1066
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3309305856
theorem step0 : Link 3309305856 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3309305856 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3309305856 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3309305856 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3309305856 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1578 (select marks 3) ⟨3638597412707541808615,3638599284488166716336,24101296081905,24101305825092,p1066,true⟩) 3640897745822308150477 3640899618777174320934 24101992634307 24102002381590 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1578 ⟨3638597412707541808615,3638599284488166716336,24101296081905,24101305825092,p1066,true⟩) 3640897745822308150477 3640899618777174320934 24101992634307 24102002381590 = true :=
  Parallel.done (i:=1578) mask leaf

end Psi094.Range32.Chunks.C1066
