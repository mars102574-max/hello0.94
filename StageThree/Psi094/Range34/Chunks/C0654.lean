import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0654
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5666504704
theorem step0 : Link 5666504704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5666504704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5666504704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5666504704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5666504704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5666504704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5666504704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5666504704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5666504704 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2702 (select marks 7) ⟨6230393992895472849682,6230397318564807233189,24692648101718,24692662448809,Data.p0654,true⟩) 6232705647069964915690 6232708974203024831753 24693054949053 24693069300240 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2702 ⟨6230393992895472849682,6230397318564807233189,24692648101718,24692662448809,Data.p0654,true⟩) 6232705647069964915690 6232708974203024831753 24693054949053 24693069300240 = true :=
  finish (i:=2702) mask leaf

end Psi094.Range34.Chunks.C0654
