import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1334
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3871342592
theorem step0 : Link 3871342592 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3871342592 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3871342592 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3871342592 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3871342592 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1846 (select marks 3) ⟨4256607973301857720067,4256610180033369204452,24273768042679,24273778883594,p1334,true⟩) 4258914701278691316161 4258916909275554220480 24274363497449 24274374342460 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1846 ⟨4256607973301857720067,4256610180033369204452,24273768042679,24273778883594,p1334,true⟩) 4258914701278691316161 4258916909275554220480 24274363497449 24274374342460 = true :=
  Parallel.done (i:=1846) mask leaf

end Psi094.Range32.Chunks.C1334
