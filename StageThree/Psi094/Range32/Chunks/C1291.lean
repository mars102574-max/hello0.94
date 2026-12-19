import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1291
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3781165056
theorem step0 : Link 3781165056 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3781165056 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3781165056 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3781165056 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3781165056 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1803 (select marks 3) ⟨4157464944355079758177,4157467092741552832387,24247853545301,24247864210088,p1291,true⟩) 4159774775249639828913 4159776925033879026800 24248463197278 24248473866161 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1803 ⟨4157464944355079758177,4157467092741552832387,24247853545301,24247864210088,p1291,true⟩) 4159774775249639828913 4159776925033879026800 24248463197278 24248473866161 = true :=
  Parallel.done (i:=1803) mask leaf

end Psi094.Range32.Chunks.C1291
