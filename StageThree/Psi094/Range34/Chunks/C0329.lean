import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0329
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4984930304
theorem step0 : Link 4984930304 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4984930304 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4984930304 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4984930304 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4984930304 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4984930304 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4984930304 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4984930304 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4984930304 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2377 (select marks 7) ⟨5480978326609028332442,5480981222395792660389,24551743136642,24551756152533,Data.p0329,true⟩) 5483286690951460001936 5483289588004629286145 24552205599644 24552218619631 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2377 ⟨5480978326609028332442,5480981222395792660389,24551743136642,24551756152533,Data.p0329,true⟩) 5483286690951460001936 5483289588004629286145 24552205599644 24552218619631 = true :=
  finish (i:=2377) mask leaf

end Psi094.Range34.Chunks.C0329
