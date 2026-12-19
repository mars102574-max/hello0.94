import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0438
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5213519872
theorem step0 : Link 5213519872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5213519872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5213519872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5213519872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5213519872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5213519872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5213519872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5213519872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5213519872 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2486 (select marks 7) ⟨5732319468092943636478,5732322504029212718090,24601040356129,24601053818484,Data.p0438,true⟩) 5734630350704114096486 5734633387945727777835 24601482546152 24601496012603 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2486 ⟨5732319468092943636478,5732322504029212718090,24601040356129,24601053818484,Data.p0438,true⟩) 5734630350704114096486 5734633387945727777835 24601482546152 24601496012603 = true :=
  finish (i:=2486) mask leaf

end Psi094.Range34.Chunks.C0438
