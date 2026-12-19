import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1418
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4047503360
theorem step0 : Link 4047503360 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4047503360 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4047503360 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4047503360 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4047503360 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1930 (select marks 3) ⟨4450268493583853012642,4450270817369284543993,24322694861812,24322706046791,p1418,true⟩) 4452574640308338477526 4452576965423442447341 24323264407000 24323275596075 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1930 ⟨4450268493583853012642,4450270817369284543993,24322694861812,24322706046791,p1418,true⟩) 4452574640308338477526 4452576965423442447341 24323264407000 24323275596075 = true :=
  Parallel.done (i:=1930) mask leaf

end Psi094.Range32.Chunks.C1418
