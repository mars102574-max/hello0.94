import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0783
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5937037312
theorem step0 : Link 5937037312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5937037312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5937037312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5937037312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5937037312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5937037312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5937037312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5937037312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5937037312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2831 (select marks 7) ⟨6527835408330497038336,6527838914862884490479,24743926547146,24743941422621,Data.p0783,true⟩) 6530137675537941638301 6530141183489861559825 24744314858846 24744329738417 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2831 ⟨6527835408330497038336,6527838914862884490479,24743926547146,24743941422621,Data.p0783,true⟩) 6530137675537941638301 6530141183489861559825 24744314858846 24744329738417 = true :=
  finish (i:=2831) mask leaf

end Psi094.Range34.Chunks.C0783
