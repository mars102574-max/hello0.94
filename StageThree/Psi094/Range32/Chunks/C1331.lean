import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1331
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3865051136
theorem step0 : Link 3865051136 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3865051136 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3865051136 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3865051136 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3865051136 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1843 (select marks 3) ⟨4249683396463672458603,4249685598686097019570,24271979741065,24271990569692,p1331,true⟩) 4251994469158240447993 4251996672645553494348 24272576164839 24272586997562 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1843 ⟨4249683396463672458603,4249685598686097019570,24271979741065,24271990569692,p1331,true⟩) 4251994469158240447993 4251996672645553494348 24272576164839 24272586997562 = true :=
  Parallel.done (i:=1843) mask leaf

end Psi094.Range32.Chunks.C1331
