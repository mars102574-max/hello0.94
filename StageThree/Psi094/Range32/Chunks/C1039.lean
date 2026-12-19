import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1039
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3252682752
theorem step0 : Link 3252682752 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3252682752 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3252682752 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3252682752 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3252682752 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1551 (select marks 3) ⟨3576352684095158208485,3576354524941993922110,24082320401567,24082330034162,p1039,true⟩) 3578661502084690224706 3578663344169852485658 24083029075780 24083038712471 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1551 ⟨3576352684095158208485,3576354524941993922110,24082320401567,24082330034162,p1039,true⟩) 3578661502084690224706 3578663344169852485658 24083029075780 24083038712471 = true :=
  Parallel.done (i:=1551) mask leaf

end Psi094.Range32.Chunks.C1039
