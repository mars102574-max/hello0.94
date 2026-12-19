import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1274
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3745513472
theorem step0 : Link 3745513472 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3745513472 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3745513472 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3745513472 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3745513472 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1786 (select marks 3) ⟨4118273427564870593310,4118275553797962377299,24237437404616,24237447999771,p1274,true⟩) 4120571404056558202909 4120573531526963198089 24238052857950 24238063457201 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1786 ⟨4118273427564870593310,4118275553797962377299,24237437404616,24237447999771,p1274,true⟩) 4120571404056558202909 4120573531526963198089 24238052857950 24238063457201 = true :=
  Parallel.done (i:=1786) mask leaf

end Psi094.Range32.Chunks.C1274
