import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0552
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5452595200
theorem step0 : Link 5452595200 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5452595200 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5452595200 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5452595200 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5452595200 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5452595200 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5452595200 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5452595200 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5452595200 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2600 (select marks 7) ⟨5995170203149445289795,5995173390062178292200,24650338274024,24650352203323,Data.p0552,true⟩) 5997476163474820782221 5997479351729528639239 24650761079327 24650775012722 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2600 ⟨5995170203149445289795,5995173390062178292200,24650338274024,24650352203323,Data.p0552,true⟩) 5997476163474820782221 5997479351729528639239 24650761079327 24650775012722 = true :=
  finish (i:=2600) mask leaf

end Psi094.Range34.Chunks.C0552
