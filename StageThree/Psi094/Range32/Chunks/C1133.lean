import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1133
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3449815040
theorem step0 : Link 3449815040 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3449815040 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3449815040 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3449815040 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3449815040 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1645 (select marks 3) ⟨3793092886384751026598,3793094837163141407524,24147015994629,24147026012248,p1133,true⟩) 3795402109499801983228 3795404061407274577969 24147684185317 24147694207032 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1645 ⟨3793092886384751026598,3793094837163141407524,24147015994629,24147026012248,p1133,true⟩) 3795402109499801983228 3795404061407274577969 24147684185317 24147694207032 = true :=
  Parallel.done (i:=1645) mask leaf

end Psi094.Range32.Chunks.C1133
