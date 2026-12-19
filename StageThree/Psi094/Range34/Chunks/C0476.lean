import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0476
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5293211648
theorem step0 : Link 5293211648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5293211648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5293211648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5293211648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5293211648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5293211648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5293211648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5293211648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5293211648 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2524 (select marks 7) ⟨5819951146994791164004,5819954232740139940490,24617719800276,24617733418279,Data.p0476,true⟩) 5822256124463786468403 5822259211524271370445 24618155334202 24618168956301 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2524 ⟨5819951146994791164004,5819954232740139940490,24617719800276,24617733418279,Data.p0476,true⟩) 5822256124463786468403 5822259211524271370445 24618155334202 24618168956301 = true :=
  finish (i:=2524) mask leaf

end Psi094.Range34.Chunks.C0476
