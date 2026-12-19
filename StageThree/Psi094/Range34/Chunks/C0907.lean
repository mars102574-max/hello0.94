import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0907
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6197084160
theorem step0 : Link 6197084160 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6197084160 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6197084160 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6197084160 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6197084160 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6197084160 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6197084160 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6197084160 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6197084160 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2955 (select marks 7) ⟨6813793897364260601303,6813797583216616157316,24791060810975,24791076194354,Data.p0907,true⟩) 6816106127359134248283 6816109814680342332694 24791432830690 24791448218165 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2955 ⟨6813793897364260601303,6813797583216616157316,24791060810975,24791076194354,Data.p0907,true⟩) 6816106127359134248283 6816109814680342332694 24791432830690 24791448218165 = true :=
  finish (i:=2955) mask leaf

end Psi094.Range34.Chunks.C0907
