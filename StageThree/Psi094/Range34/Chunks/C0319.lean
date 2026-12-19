import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0319
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4963958784
theorem step0 : Link 4963958784 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4963958784 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4963958784 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4963958784 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4963958784 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4963958784 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4963958784 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4963958784 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4963958784 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2367 (select marks 7) ⟨5457931497051374668693,5457934380213140627589,24547107776568,24547120751499,Data.p0319,true⟩) 5460237375949155728919 5460240260372534289742 24547572192961 24547585171988 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2367 ⟨5457931497051374668693,5457934380213140627589,24547107776568,24547120751499,Data.p0319,true⟩) 5460237375949155728919 5460240260372534289742 24547572192961 24547585171988 = true :=
  finish (i:=2367) mask leaf

end Psi094.Range34.Chunks.C0319
