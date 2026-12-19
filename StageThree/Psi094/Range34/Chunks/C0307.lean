import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0307
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4938792960
theorem step0 : Link 4938792960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4938792960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4938792960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4938792960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4938792960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4938792960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4938792960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4938792960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4938792960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2355 (select marks 7) ⟨5430262382588289495083,5430265250638250085834,24541519424958,24541532350737,Data.p0307,true⟩) 5432564092247238009047 5432566961552420875163 24541986207316 24541999137191 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2355 ⟨5430262382588289495083,5430265250638250085834,24541519424958,24541532350737,Data.p0307,true⟩) 5432564092247238009047 5432566961552420875163 24541986207316 24541999137191 = true :=
  finish (i:=2355) mask leaf

end Psi094.Range34.Chunks.C0307
