import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0337
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5001707520
theorem step0 : Link 5001707520 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5001707520 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5001707520 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5001707520 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5001707520 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5001707520 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5001707520 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5001707520 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5001707520 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2385 (select marks 7) ⟨5499411611164478622274,5499414517128677643653,24555437405580,24555450454239,Data.p0337,true⟩) 5501720003545547204636 5501722910778915086304 24555898317663 24555911370418 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2385 ⟨5499411611164478622274,5499414517128677643653,24555437405580,24555450454239,Data.p0337,true⟩) 5501720003545547204636 5501722910778915086304 24555898317663 24555911370418 = true :=
  finish (i:=2385) mask leaf

end Psi094.Range34.Chunks.C0337
