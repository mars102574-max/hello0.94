import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0486
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5314183168
theorem step0 : Link 5314183168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5314183168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5314183168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5314183168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5314183168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5314183168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5314183168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5314183168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5314183168 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2534 (select marks 7) ⟨5843000969090140478159,5843004068002092623306,24622067395368,24622081054331,Data.p0486,true⟩) 5845305996550502386769 5845309096781108100506 24622501210862 24622514873921 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2534 ⟨5843000969090140478159,5843004068002092623306,24622067395368,24622081054331,Data.p0486,true⟩) 5845305996550502386769 5845309096781108100506 24622501210862 24622514873921 = true :=
  finish (i:=2534) mask leaf

end Psi094.Range34.Chunks.C0486
