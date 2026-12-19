import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1208
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3607101440
theorem step0 : Link 3607101440 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3607101440 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3607101440 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3607101440 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3607101440 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1720 (select marks 3) ⟨3966052081089406119065,3966054123632786664451,24196036340561,24196046665380,p1208,true⟩) 3968354557939789358620 3968356601525241026584 24196675403371 24196685732286 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1720 ⟨3966052081089406119065,3966054123632786664451,24196036340561,24196046665380,p1208,true⟩) 3968354557939789358620 3968356601525241026584 24196675403371 24196685732286 = true :=
  Parallel.done (i:=1720) mask leaf

end Psi094.Range32.Chunks.C1208
