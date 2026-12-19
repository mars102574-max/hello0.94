import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1327
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3856662528
theorem step0 : Link 3856662528 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3856662528 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3856662528 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3856662528 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3856662528 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1839 (select marks 3) ⟨4240460474394669235844,4240462671219992463401,24269590805404,24269601617647,p1327,true⟩) 4242765798431047465654 4242767996339033286276 24270188526108 24270199342447 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1839 ⟨4240460474394669235844,4240462671219992463401,24269590805404,24269601617647,p1327,true⟩) 4242765798431047465654 4242767996339033286276 24270188526108 24270199342447 = true :=
  Parallel.done (i:=1839) mask leaf

end Psi094.Range32.Chunks.C1327
