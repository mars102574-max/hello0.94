import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0984
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3137339392
theorem step0 : Link 3137339392 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3137339392 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3137339392 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3137339392 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3137339392 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1496 (select marks 3) ⟨3449527631574153810672,3449529411116817929657,24042622657196,24042632064511,p0984,true⟩) 3451830517172226206193 3451832297684861487628 24043357377007 24043366788418 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1496 ⟨3449527631574153810672,3449529411116817929657,24042622657196,24042632064511,p0984,true⟩) 3451830517172226206193 3451832297684861487628 24043357377007 24043366788418 = true :=
  Parallel.done (i:=1496) mask leaf

end Psi094.Range32.Chunks.C0984
