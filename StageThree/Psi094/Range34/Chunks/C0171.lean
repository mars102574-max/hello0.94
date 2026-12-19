import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0171
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4653580288
theorem step0 : Link 4653580288 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4653580288 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4653580288 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4653580288 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4653580288 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2219 (select marks 3) ⟨5116657038784257379461,5116659738844944882143,24476116317655,24476128686378,Data.p0171,true⟩) 5118956740048560463358 5118959441316998711230 24476611702295 24476624075114 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2219 ⟨5116657038784257379461,5116659738844944882143,24476116317655,24476128686378,Data.p0171,true⟩) 5118956740048560463358 5118959441316998711230 24476611702295 24476624075114 = true :=
  finish (i:=2219) mask leaf
end Psi094.Range34.Chunks.C0171
