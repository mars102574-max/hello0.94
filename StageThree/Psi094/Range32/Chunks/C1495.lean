import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1495
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4208984064
theorem step0 : Link 4208984064 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4208984064 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4208984064 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4208984064 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4208984064 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2007 (select marks 3) ⟨4627816581573216721157,4627819016468941181900,24365708743319,24365720243690,p1495,true⟩) 4630119787888113442153 4630122224682426486909 24366256442837 24366267947304 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2007 ⟨4627816581573216721157,4627819016468941181900,24365708743319,24365720243690,p1495,true⟩) 4630119787888113442153 4630122224682426486909 24366256442837 24366267947304 = true :=
  Parallel.done (i:=2007) mask leaf

end Psi094.Range32.Chunks.C1495
