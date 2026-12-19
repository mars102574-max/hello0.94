import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0721
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5807013888
theorem step0 : Link 5807013888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5807013888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5807013888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5807013888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5807013888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5807013888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5807013888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5807013888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5807013888 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2769 (select marks 7) ⟨6384886109012471897148,6384889527975041584279,24719579377896,24719593999419,Data.p0721,true⟩) 6387192488988574017009 6387195909352082309234 24719976382677 24719991008296 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2769 ⟨6384886109012471897148,6384889527975041584279,24719579377896,24719593999419,Data.p0721,true⟩) 6387192488988574017009 6387195909352082309234 24719976382677 24719991008296 = true :=
  finish (i:=2769) mask leaf

end Psi094.Range34.Chunks.C0721
