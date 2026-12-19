import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0371
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5073010688
theorem step0 : Link 5073010688 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5073010688 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5073010688 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5073010688 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5073010688 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5073010688 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5073010688 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5073010688 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5073010688 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2419 (select marks 7) ⟨5577813535893744548808,5577816485156464086356,24571001026753,24571014214676,Data.p0371,true⟩) 5580127727877796888124 5580130678424602506611 24571455461833 24571468653852 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2419 ⟨5577813535893744548808,5577816485156464086356,24571001026753,24571014214676,Data.p0371,true⟩) 5580127727877796888124 5580130678424602506611 24571455461833 24571468653852 = true :=
  finish (i:=2419) mask leaf

end Psi094.Range34.Chunks.C0371
