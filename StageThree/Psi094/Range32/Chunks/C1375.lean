import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1375
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3957325824
theorem step0 : Link 3957325824 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3957325824 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3957325824 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3957325824 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3957325824 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1887 (select marks 3) ⟨4351142031419803410039,4351144293326558277224,24297921059230,24297932068081,p1375,true⟩) 4353448721337431841993 4353450984540566104915 24298503579553 24298514592500 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1887 ⟨4351142031419803410039,4351144293326558277224,24297921059230,24297932068081,p1375,true⟩) 4353448721337431841993 4353450984540566104915 24298503579553 24298514592500 = true :=
  Parallel.done (i:=1887) mask leaf

end Psi094.Range32.Chunks.C1375
