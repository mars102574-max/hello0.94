import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1075
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3328180224
theorem step0 : Link 3328180224 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3328180224 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3328180224 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3328180224 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3328180224 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1587 (select marks 3) ⟨3659358525933035040381,3659360408079624416850,24107549224338,24107559004389,p1075,true⟩) 3661664217006971620133 3661666100245887750241 24108241827762 24108251611909 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1587 ⟨3659358525933035040381,3659360408079624416850,24107549224338,24107559004389,p1075,true⟩) 3661664217006971620133 3661666100245887750241 24108241827762 24108251611909 = true :=
  Parallel.done (i:=1587) mask leaf

end Psi094.Range32.Chunks.C1075
