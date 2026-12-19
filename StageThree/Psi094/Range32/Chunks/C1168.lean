import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1168
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3523215360
theorem step0 : Link 3523215360 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3523215360 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3523215360 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3523215360 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3523215360 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1680 (select marks 3) ⟨3873814594010496071657,3873816587050737899173,24170164380030,24170174541009,p1168,true⟩) 3876124894029744690787 3876126888460205966167 24170818654167 24170828819242 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1680 ⟨3873814594010496071657,3873816587050737899173,24170164380030,24170174541009,p1168,true⟩) 3876124894029744690787 3876126888460205966167 24170818654167 24170828819242 = true :=
  Parallel.done (i:=1680) mask leaf

end Psi094.Range32.Chunks.C1168
