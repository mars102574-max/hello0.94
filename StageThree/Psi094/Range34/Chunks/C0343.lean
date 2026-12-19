import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0343
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5014290432
theorem step0 : Link 5014290432 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5014290432 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5014290432 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5014290432 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5014290432 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5014290432 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5014290432 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5014290432 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5014290432 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2391 (select marks 7) ⟨5513261816785671618216,5513264730369952230856,24558199984276,24558213057511,Data.p0343,true⟩) 5515574938440464757339 5515577853298580528737 24558659739972 24558672817303 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2391 ⟨5513261816785671618216,5513264730369952230856,24558199984276,24558213057511,Data.p0343,true⟩) 5515574938440464757339 5515577853298580528737 24558659739972 24558672817303 = true :=
  finish (i:=2391) mask leaf

end Psi094.Range34.Chunks.C0343
