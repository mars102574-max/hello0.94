import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1417
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4045406208
theorem step0 : Link 4045406208 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4045406208 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4045406208 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4045406208 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4045406208 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1929 (select marks 3) ⟨4447960479590678566737,4447962801614815463216,24322125021445,24322136202328,p1417,true⟩) 4450268493583853012642 4450270817369284543993 24322694861812 24322706046791 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1929 ⟨4447960479590678566737,4447962801614815463216,24322125021445,24322136202328,p1417,true⟩) 4450268493583853012642 4450270817369284543993 24322694861812 24322706046791 = true :=
  Parallel.done (i:=1929) mask leaf

end Psi094.Range32.Chunks.C1417
