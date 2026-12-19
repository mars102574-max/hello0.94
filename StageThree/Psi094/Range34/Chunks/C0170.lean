import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0170
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4651483136
theorem step0 : Link 4651483136 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4651483136 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4651483136 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4651483136 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4651483136 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2218 (select marks 3) ⟨5114360406859528796918,5114363105714422775794,24475620709718,24475633074345,Data.p0170,true⟩) 5116657038784257379461 5116659738844944882143 24476116317655 24476128686378 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2218 ⟨5114360406859528796918,5114363105714422775794,24475620709718,24475633074345,Data.p0170,true⟩) 5116657038784257379461 5116659738844944882143 24476116317655 24476128686378 = true :=
  finish (i:=2218) mask leaf
end Psi094.Range34.Chunks.C0170
