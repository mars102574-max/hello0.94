import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0150
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4609540096
theorem step0 : Link 4609540096 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4609540096 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4609540096 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4609540096 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4609540096 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2198 (select marks 3) ⟨5068243238582161489844,5068245913209651323175,24465661346162,24465673628869,Data.p0150,true⟩) 5070548086494094696392 5070550762324892951425 24466161462725 24466173749528 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2198 ⟨5068243238582161489844,5068245913209651323175,24465661346162,24465673628869,Data.p0150,true⟩) 5070548086494094696392 5070550762324892951425 24466161462725 24466173749528 = true :=
  finish (i:=2198) mask leaf
end Psi094.Range34.Chunks.C0150
