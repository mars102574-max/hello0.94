import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1290
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3779067904
theorem step0 : Link 3779067904 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3779067904 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3779067904 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3779067904 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3779067904 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1802 (select marks 3) ⟨4155162470077163954838,4155164617070296676897,24247243555097,24247254215788,p1290,true⟩) 4157464944355079758177 4157467092741552832387 24247853545301 24247864210088 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1802 ⟨4155162470077163954838,4155164617070296676897,24247243555097,24247254215788,p1290,true⟩) 4157464944355079758177 4157467092741552832387 24247853545301 24247864210088 = true :=
  Parallel.done (i:=1802) mask leaf

end Psi094.Range32.Chunks.C1290
