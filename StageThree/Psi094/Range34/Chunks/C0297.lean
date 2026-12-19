import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0297
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4917821440
theorem step0 : Link 4917821440 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4917821440 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4917821440 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4917821440 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4917821440 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4917821440 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4917821440 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4917821440 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4917821440 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2345 (select marks 7) ⟨5407198176981314189995,5407201032472214598569,24536840669651,24536853554470,Data.p0297,true⟩) 5409502257352003033469 5409505114095992985178 24537309442137 24537322331052 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2345 ⟨5407198176981314189995,5407201032472214598569,24536840669651,24536853554470,Data.p0297,true⟩) 5409502257352003033469 5409505114095992985178 24537309442137 24537322331052 = true :=
  finish (i:=2345) mask leaf

end Psi094.Range34.Chunks.C0297
