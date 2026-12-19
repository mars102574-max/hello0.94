import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1420
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4051697664
theorem step0 : Link 4051697664 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4051697664 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4051697664 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4051697664 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4051697664 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1932 (select marks 3) ⟨4454880050382576509835,4454882377044654195415,24323833657315,24323844850486,p1420,true⟩) 4457190281971798196972 4457192610184357162446 24324402613063 24324413810330 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1932 ⟨4454880050382576509835,4454882377044654195415,24323833657315,24323844850486,p1420,true⟩) 4457190281971798196972 4457192610184357162446 24324402613063 24324413810330 = true :=
  Parallel.done (i:=1932) mask leaf

end Psi094.Range32.Chunks.C1420
