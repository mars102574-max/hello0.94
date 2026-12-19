import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1777
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8021606400
theorem step0 : Link 8021606400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8021606400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8021606400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8021606400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8021606400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8021606400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8021606400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8021606400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8021606400 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8021606400 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8021606400 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3825 (select marks 9) ⟨8819846582745530139125,8819851680161464641209,25074798394092,25074817340991,Data.p1777,true⟩) 8822148826000610540658 8822153925187063383564 25075085808019 25075104759014 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3825 ⟨8819846582745530139125,8819851680161464641209,25074798394092,25074817340991,Data.p1777,true⟩) 8822148826000610540658 8822153925187063383564 25075085808019 25075104759014 = true :=
  finish (i:=3825) mask leaf

end Psi094.Range34.Chunks.C1777
