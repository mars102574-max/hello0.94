import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1908
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8296333312
theorem step0 : Link 8296333312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8296333312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8296333312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8296333312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8296333312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8296333312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8296333312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8296333312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8296333312 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8296333312 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8296333312 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3956 (select marks 9) ⟨9121933724872888035535,9121939058392446873118,25111824058620,25111843542095,Data.p1908,true⟩) 9124239555558307103891 9124244890891985305017 25112101956165 25112121443736 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3956 ⟨9121933724872888035535,9121939058392446873118,25111824058620,25111843542095,Data.p1908,true⟩) 9124239555558307103891 9124244890891985305017 25112101956165 25112121443736 = true :=
  finish (i:=3956) mask leaf

end Psi094.Range34.Chunks.C1908
