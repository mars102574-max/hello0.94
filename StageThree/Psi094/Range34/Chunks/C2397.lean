import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2397
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9321840640
theorem step0 : Link 9321840640 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9321840640 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9321840640 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9321840640 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9321840640 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9321840640 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9321840640 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9321840640 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9321840640 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9321840640 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9321840640 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4445 (select marks 9) ⟨10249484455262164562481,10249490723155672982720,25239967004411,25239988490830,Data.p2397,true⟩) 10251792383892387240380 10251798653800434069865 25240214333254 25240235823769 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4445 ⟨10249484455262164562481,10249490723155672982720,25239967004411,25239988490830,Data.p2397,true⟩) 10251792383892387240380 10251798653800434069865 25240214333254 25240235823769 = true :=
  finish (i:=4445) mask leaf

end Psi094.Range34.Chunks.C2397
