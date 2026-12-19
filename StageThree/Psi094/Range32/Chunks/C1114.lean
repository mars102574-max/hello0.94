import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1114
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3409969152
theorem step0 : Link 3409969152 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3409969152 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3409969152 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3409969152 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3409969152 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1626 (select marks 3) ⟨3749270253637161078723,3749272181927417969374,24134242602654,24134252542449,p1114,true⟩) 3751574671559747143394 3751576601068344269252 24134918598858 24134928542749 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1626 ⟨3749270253637161078723,3749272181927417969374,24134242602654,24134252542449,p1114,true⟩) 3751574671559747143394 3751576601068344269252 24134918598858 24134928542749 = true :=
  Parallel.done (i:=1626) mask leaf

end Psi094.Range32.Chunks.C1114
