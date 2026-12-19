import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0771
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5911871488
theorem step0 : Link 5911871488 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5911871488 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5911871488 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5911871488 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5911871488 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5911871488 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5911871488 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5911871488 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5911871488 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2819 (select marks 7) ⟨6500170892311979505291,6500174381810543787912,24739256078170,24739270904493,Data.p0771,true⟩) 6502469508898774402597 6502472999810470730710 24739646042565 24739660872984 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2819 ⟨6500170892311979505291,6500174381810543787912,24739256078170,24739270904493,Data.p0771,true⟩) 6502469508898774402597 6502472999810470730710 24739646042565 24739660872984 = true :=
  finish (i:=2819) mask leaf

end Psi094.Range34.Chunks.C0771
