import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1465
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4146069504
theorem step0 : Link 4146069504 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4146069504 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4146069504 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4146069504 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4146069504 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1977 (select marks 3) ⟨4558651046892761565614,4558653438348038956756,24349149593023,24349160970514,p1465,true⟩) 4560958520171820966301 4560960913234377972932 24349705601549 24349716983136 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1977 ⟨4558651046892761565614,4558653438348038956756,24349149593023,24349160970514,p1465,true⟩) 4560958520171820966301 4560960913234377972932 24349705601549 24349716983136 = true :=
  Parallel.done (i:=1977) mask leaf

end Psi094.Range32.Chunks.C1465
