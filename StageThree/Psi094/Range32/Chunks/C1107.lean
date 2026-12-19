import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1107
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3395289088
theorem step0 : Link 3395289088 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3395289088 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3395289088 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3395289088 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3395289088 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1619 (select marks 3) ⟨3733131735421181928723,3733133655498406878254,24129498956088,24129508867211,p1107,true⟩) 3735438149749745948504 3735440070938730526878 24130177874162 24130187789381 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1619 ⟨3733131735421181928723,3733133655498406878254,24129498956088,24129508867211,p1107,true⟩) 3735438149749745948504 3735440070938730526878 24130177874162 24130187789381 = true :=
  Parallel.done (i:=1619) mask leaf

end Psi094.Range32.Chunks.C1107
