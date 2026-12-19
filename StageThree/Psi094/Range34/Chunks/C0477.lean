import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0477
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5295308800
theorem step0 : Link 5295308800 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5295308800 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5295308800 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5295308800 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5295308800 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5295308800 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5295308800 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5295308800 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5295308800 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2525 (select marks 7) ⟨5822256124463786468403,5822259211524271370445,24618155334202,24618168956301,Data.p0477,true⟩) 5824563210663072875543 5824566299040174586857 24618590695673 24618604321868 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2525 ⟨5822256124463786468403,5822259211524271370445,24618155334202,24618168956301,Data.p0477,true⟩) 5824563210663072875543 5824566299040174586857 24618590695673 24618604321868 = true :=
  finish (i:=2525) mask leaf

end Psi094.Range34.Chunks.C0477
