import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1276
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3749707776
theorem step0 : Link 3749707776 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3749707776 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3749707776 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3749707776 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3749707776 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1788 (select marks 3) ⟨4122881755942429831375,4122883884793362229701,24238667966973,24238678570320,p1276,true⟩) 4125184070771826541156 4125186200687126359848 24239282732071 24239293339514 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1788 ⟨4122881755942429831375,4122883884793362229701,24238667966973,24238678570320,p1276,true⟩) 4125184070771826541156 4125186200687126359848 24239282732071 24239293339514 = true :=
  Parallel.done (i:=1788) mask leaf

end Psi094.Range32.Chunks.C1276
