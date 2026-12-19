import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2570
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9684647936
theorem step0 : Link 9684647936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9684647936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9684647936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9684647936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9684647936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9684647936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9684647936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9684647936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9684647936 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9684647936 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9684647936 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4618 (select marks 9) ⟨10648405312697790040415,10648411931597532199573,25281947945230,25281970140257,Data.p2570,true⟩) 10650716675077923465455 10650723296063048537715 25282186009521 25282208208644 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4618 ⟨10648405312697790040415,10648411931597532199573,25281947945230,25281970140257,Data.p2570,true⟩) 10650716675077923465455 10650723296063048537715 25282186009521 25282208208644 = true :=
  finish (i:=4618) mask leaf

end Psi094.Range34.Chunks.C2570
