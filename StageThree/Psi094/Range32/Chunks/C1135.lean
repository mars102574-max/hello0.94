import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1135
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3454009344
theorem step0 : Link 3454009344 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3454009344 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3454009344 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3454009344 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3454009344 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1647 (select marks 3) ⟨3797708148514753373169,3797710101659355956083,24148351970178,24148361995989,p1135,true⟩) 3800013913235054017634 3800015867617627784000 24149019349703 24149029379610 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1647 ⟨3797708148514753373169,3797710101659355956083,24148351970178,24148361995989,p1135,true⟩) 3800013913235054017634 3800015867617627784000 24149019349703 24149029379610 = true :=
  Parallel.done (i:=1647) mask leaf

end Psi094.Range32.Chunks.C1135
