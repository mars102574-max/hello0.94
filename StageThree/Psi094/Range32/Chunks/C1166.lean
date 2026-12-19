import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1166
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3519021056
theorem step0 : Link 3519021056 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3519021056 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3519021056 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3519021056 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3519021056 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1678 (select marks 3) ⟨3869206181752596514028,3869208172377629859849,24168854662603,24168864815390,p1166,true⟩) 3871513142250374798895 3871515134024482222642 24169509716332 24169519873215 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1678 ⟨3869206181752596514028,3869208172377629859849,24168854662603,24168864815390,p1166,true⟩) 3871513142250374798895 3871515134024482222642 24169509716332 24169519873215 = true :=
  Parallel.done (i:=1678) mask leaf

end Psi094.Range32.Chunks.C1166
