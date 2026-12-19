import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0985
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3139436544
theorem step0 : Link 3139436544 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3139436544 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3139436544 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3139436544 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3139436544 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1497 (select marks 3) ⟨3451830517172226206193,3451832297684861487628,24043357377007,24043366788418,p0985,true⟩) 3454139171489417503116 3454140953114625125632 24044091606184 24044101021691 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1497 ⟨3451830517172226206193,3451832297684861487628,24043357377007,24043366788418,p0985,true⟩) 3454139171489417503116 3454140953114625125632 24044091606184 24044101021691 = true :=
  Parallel.done (i:=1497) mask leaf

end Psi094.Range32.Chunks.C0985
