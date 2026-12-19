import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1494
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4206886912
theorem step0 : Link 4206886912 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4206886912 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4206886912 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4206886912 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4206886912 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2006 (select marks 3) ⟨4625509357777225920104,4625511791280244206760,24365160770839,24365172267114,p1494,true⟩) 4627816581573216721157 4627819016468941181900 24365708743319 24365720243690 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2006 ⟨4625509357777225920104,4625511791280244206760,24365160770839,24365172267114,p1494,true⟩) 4627816581573216721157 4627819016468941181900 24365708743319 24365720243690 = true :=
  Parallel.done (i:=2006) mask leaf

end Psi094.Range32.Chunks.C1494
