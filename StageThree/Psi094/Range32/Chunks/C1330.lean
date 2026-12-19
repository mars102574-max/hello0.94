import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1330
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3862953984
theorem step0 : Link 3862953984 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3862953984 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3862953984 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3862953984 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3862953984 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1842 (select marks 3) ⟨4247384941106466796083,4247387142248461056404,24271382993587,24271393818118,p1330,true⟩) 4249683396463672458603 4249685598686097019570 24271979741065 24271990569692 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1842 ⟨4247384941106466796083,4247387142248461056404,24271382993587,24271393818118,p1330,true⟩) 4249683396463672458603 4249685598686097019570 24271979741065 24271990569692 = true :=
  Parallel.done (i:=1842) mask leaf

end Psi094.Range32.Chunks.C1330
