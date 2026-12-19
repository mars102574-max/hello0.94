import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1186
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3560964096
theorem step0 : Link 3560964096 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3560964096 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3560964096 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3560964096 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3560964096 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1698 (select marks 3) ⟨3915330372414159213836,3915332388340872907750,24181882156533,24181892391240,p1186,true⟩) 3917631768766280493911 3917633785727379131438 24182529496903 24182539735706 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1698 ⟨3915330372414159213836,3915332388340872907750,24181882156533,24181892391240,p1186,true⟩) 3917631768766280493911 3917633785727379131438 24182529496903 24182539735706 = true :=
  Parallel.done (i:=1698) mask leaf

end Psi094.Range32.Chunks.C1186
