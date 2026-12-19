import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1273
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3743416320
theorem step0 : Link 3743416320 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3743416320 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3743416320 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3743416320 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3743416320 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1785 (select marks 3) ⟨4115964283578058733939,4115966408744619533973,24236821606584,24236832197643,p1273,true⟩) 4118273427564870593310 4118275553797962377299 24237437404616 24237447999771 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1785 ⟨4115964283578058733939,4115966408744619533973,24236821606584,24236832197643,p1273,true⟩) 4118273427564870593310 4118275553797962377299 24237437404616 24237447999771 = true :=
  Parallel.done (i:=1785) mask leaf

end Psi094.Range32.Chunks.C1273
