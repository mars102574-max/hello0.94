import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0929
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6243221504
theorem step0 : Link 6243221504 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6243221504 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6243221504 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6243221504 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6243221504 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6243221504 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6243221504 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6243221504 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6243221504 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2977 (select marks 7) ⟨6864520860618421161950,6864524578786199170100,24799216307835,24799231781326,Data.p0929,true⟩) 6866820781837210824904 6866824501473649793188 24799585578768 24799601056355 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2977 ⟨6864520860618421161950,6864524578786199170100,24799216307835,24799231781326,Data.p0929,true⟩) 6866820781837210824904 6866824501473649793188 24799585578768 24799601056355 = true :=
  finish (i:=2977) mask leaf

end Psi094.Range34.Chunks.C0929
