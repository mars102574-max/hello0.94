import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1117
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3416260608
theorem step0 : Link 3416260608 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3416260608 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3416260608 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3416260608 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3416260608 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1629 (select marks 3) ⟨3756186814429606654961,3756188746378855227532,24136269345699,24136279297782,p1117,true⟩) 3758495963486232191257 3758497896658323828898 24136944097350 24136954053529 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1629 ⟨3756186814429606654961,3756188746378855227532,24136269345699,24136279297782,p1117,true⟩) 3758495963486232191257 3758497896658323828898 24136944097350 24136954053529 = true :=
  Parallel.done (i:=1629) mask leaf

end Psi094.Range32.Chunks.C1117
