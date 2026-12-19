import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1207
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3605004288
theorem step0 : Link 3605004288 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3605004288 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3605004288 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3605004288 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3605004288 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1719 (select marks 3) ⟨3963743664586069482756,3963745706085019546410,24195396906095,24195407226818,p1207,true⟩) 3966052081089406119065 3966054123632786664451 24196036340561 24196046665380 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1719 ⟨3963743664586069482756,3963745706085019546410,24195396906095,24195407226818,p1207,true⟩) 3966052081089406119065 3966054123632786664451 24196036340561 24196046665380 = true :=
  Parallel.done (i:=1719) mask leaf

end Psi094.Range32.Chunks.C1207
