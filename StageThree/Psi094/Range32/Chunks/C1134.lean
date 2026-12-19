import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1134
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3451912192
theorem step0 : Link 3451912192 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3451912192 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3451912192 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3451912192 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3451912192 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1646 (select marks 3) ⟨3795402109499801983228,3795404061407274577969,24147684185317,24147694207032,p1134,true⟩) 3797708148514753373169 3797710101659355956083 24148351970178 24148361995989 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1646 ⟨3795402109499801983228,3795404061407274577969,24147684185317,24147694207032,p1134,true⟩) 3797708148514753373169 3797710101659355956083 24148351970178 24148361995989 = true :=
  Parallel.done (i:=1646) mask leaf

end Psi094.Range32.Chunks.C1134
