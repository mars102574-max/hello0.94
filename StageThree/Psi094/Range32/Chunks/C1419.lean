import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1419
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4049600512
theorem step0 : Link 4049600512 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4049600512 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4049600512 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4049600512 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4049600512 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1931 (select marks 3) ⟨4452574640308338477526,4452576965423442447341,24323264407000,24323275596075,p1419,true⟩) 4454880050382576509835 4454882377044654195415 24323833657315 24323844850486 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1931 ⟨4452574640308338477526,4452576965423442447341,24323264407000,24323275596075,p1419,true⟩) 4454880050382576509835 4454882377044654195415 24323833657315 24323844850486 = true :=
  Parallel.done (i:=1931) mask leaf

end Psi094.Range32.Chunks.C1419
