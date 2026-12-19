import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1496
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4211081216
theorem step0 : Link 4211081216 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4211081216 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4211081216 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4211081216 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4211081216 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2008 (select marks 3) ⟨4630119787888113442153,4630122224682426486909,24366256442837,24366267947304,p1496,true⟩) 4632425555947529226106 4632427994135450952199 24366803869660 24366815378223 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2008 ⟨4630119787888113442153,4630122224682426486909,24366256442837,24366267947304,p1496,true⟩) 4632425555947529226106 4632427994135450952199 24366803869660 24366815378223 = true :=
  Parallel.done (i:=2008) mask leaf

end Psi094.Range32.Chunks.C1496
