import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0719
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5802819584
theorem step0 : Link 5802819584 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5802819584 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5802819584 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5802819584 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5802819584 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5802819584 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5802819584 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5802819584 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5802819584 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2767 (select marks 7) ⟨6380275956819977198099,6380279372984035858892,24718784938023,24718799551354,Data.p0719,true⟩) 6382580458185458197042 6382583875748250022301 24719182229712 24719196847139 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2767 ⟨6380275956819977198099,6380279372984035858892,24718784938023,24718799551354,Data.p0719,true⟩) 6382580458185458197042 6382583875748250022301 24719182229712 24719196847139 = true :=
  finish (i:=2767) mask leaf

end Psi094.Range34.Chunks.C0719
