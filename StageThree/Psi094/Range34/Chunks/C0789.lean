import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0789
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5949620224
theorem step0 : Link 5949620224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5949620224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5949620224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5949620224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5949620224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5949620224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5949620224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5949620224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5949620224 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2837 (select marks 7) ⟨6541671386709269872183,6541674901874783520444,24746254362891,24746269262942,Data.p0789,true⟩) 6543967510624143375865 6543971027207999268044 24746641853485 24746656757632 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2837 ⟨6541671386709269872183,6541674901874783520444,24746254362891,24746269262942,Data.p0789,true⟩) 6543967510624143375865 6543971027207999268044 24746641853485 24746656757632 = true :=
  finish (i:=2837) mask leaf

end Psi094.Range34.Chunks.C0789
