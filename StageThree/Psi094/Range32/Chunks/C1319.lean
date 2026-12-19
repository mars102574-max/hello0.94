import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1319
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3839885312
theorem step0 : Link 3839885312 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3839885312 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3839885312 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3839885312 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3839885312 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1831 (select marks 3) ⟨4222033960932690440280,4222036146474049841960,24264797305838,24264808085313,p1319,true⟩) 4224338210772365367644 4224340397913743699257 24265397637396 24265408420967 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1831 ⟨4222033960932690440280,4222036146474049841960,24264797305838,24264808085313,p1319,true⟩) 4224338210772365367644 4224340397913743699257 24265397637396 24265408420967 = true :=
  Parallel.done (i:=1831) mask leaf

end Psi094.Range32.Chunks.C1319
