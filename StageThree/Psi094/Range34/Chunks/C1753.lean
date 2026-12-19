import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1753
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7971274752
theorem step0 : Link 7971274752 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7971274752 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7971274752 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7971274752 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7971274752 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7971274752 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7971274752 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7971274752 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7971274752 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7971274752 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7971274752 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3801 (select marks 9) ⟨8764476015192587515633,8764481069898442767171,25067877823603,25067896672198,Data.p1753,true⟩) 8766772910368403474738 8766777966832094736710 25068167052079 25068185904770 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3801 ⟨8764476015192587515633,8764481069898442767171,25067877823603,25067896672198,Data.p1753,true⟩) 8766772910368403474738 8766777966832094736710 25068167052079 25068185904770 = true :=
  finish (i:=3801) mask leaf

end Psi094.Range34.Chunks.C1753
