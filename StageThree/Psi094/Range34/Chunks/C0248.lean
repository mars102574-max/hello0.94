import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0248
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4815060992
theorem step0 : Link 4815060992 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4815060992 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4815060992 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4815060992 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4815060992 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2296 (select marks 3) ⟨5294228534927535010969,5294231329245327050432,24513622487320,24513635171435,Data.p0248,true⟩) 5296535534453436008850 5296538330009118029854 24514101261977 24514113950188 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2296 ⟨5294228534927535010969,5294231329245327050432,24513622487320,24513635171435,Data.p0248,true⟩) 5296535534453436008850 5296538330009118029854 24514101261977 24514113950188 = true :=
  finish (i:=2296) mask leaf
end Psi094.Range34.Chunks.C0248
