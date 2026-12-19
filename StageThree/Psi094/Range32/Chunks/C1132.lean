import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1132
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3447717888
theorem step0 : Link 3447717888 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3447717888 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3447717888 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3447717888 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3447717888 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1644 (select marks 3) ⟨3790789719635419931614,3790791669165543684616,24146347397624,24146357411147,p1132,true⟩) 3793092886384751026598 3793094837163141407524 24147015994629 24147026012248 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1644 ⟨3790789719635419931614,3790791669165543684616,24146347397624,24146357411147,p1132,true⟩) 3793092886384751026598 3793094837163141407524 24147015994629 24147026012248 = true :=
  Parallel.done (i:=1644) mask leaf

end Psi094.Range32.Chunks.C1132
