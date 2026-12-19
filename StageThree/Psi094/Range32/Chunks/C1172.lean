import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1172
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3531603968
theorem step0 : Link 3531603968 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3531603968 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3531603968 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3531603968 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3531603968 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1684 (select marks 3) ⟨3883039828905860344550,3883041827268123823593,24172779143790,24172789321153,p1172,true⟩) 3885347183913596620970 3885349183565219201033 24173431864278 24173442045737 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1684 ⟨3883039828905860344550,3883041827268123823593,24172779143790,24172789321153,p1172,true⟩) 3885347183913596620970 3885349183565219201033 24173431864278 24173442045737 = true :=
  Parallel.done (i:=1684) mask leaf

end Psi094.Range32.Chunks.C1172
