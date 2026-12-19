import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0963
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3093299200
theorem step0 : Link 3093299200 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3093299200 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3093299200 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3093299200 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3093299200 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1475 (select marks 3) ⟨3401113178417432647568,3401114934677358059823,24027079031176,24027088352475,p0963,true⟩) 3403418852518421379822 3403420610003173673186 24027824207904 24027833533299 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1475 ⟨3401113178417432647568,3401114934677358059823,24027079031176,24027088352475,p0963,true⟩) 3403418852518421379822 3403420610003173673186 24027824207904 24027833533299 = true :=
  Parallel.done (i:=1475) mask leaf

end Psi094.Range32.Chunks.C0963
