import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1094
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6589251584
theorem step0 : Link 6589251584 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6589251584 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6589251584 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6589251584 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6589251584 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6589251584 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6589251584 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6589251584 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6589251584 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3142 (select marks 7) ⟨7244963202118712520993,7244967168692641764328,24858527354099,24858543503430,Data.p1094,true⟩) 7247270947286468562735 7247274915392407331079 24858877235964 24858893389391 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3142 ⟨7244963202118712520993,7244967168692641764328,24858527354099,24858543503430,Data.p1094,true⟩) 7247270947286468562735 7247274915392407331079 24858877235964 24858893389391 = true :=
  finish (i:=3142) mask leaf

end Psi094.Range34.Chunks.C1094
