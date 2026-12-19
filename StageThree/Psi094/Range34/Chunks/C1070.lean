import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1070
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6538919936
theorem step0 : Link 6538919936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6538919936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6538919936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6538919936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6538919936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6538919936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6538919936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6538919936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6538919936 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3118 (select marks 7) ⟨7189636255554272649295,7189640185240693329234,24850096612829,24850112663856,Data.p1070,true⟩) 7191935353089430380814 7191939284292904637116 24850449187409 24850465242532 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3118 ⟨7189636255554272649295,7189640185240693329234,24850096612829,24850112663856,Data.p1070,true⟩) 7191935353089430380814 7191939284292904637116 24850449187409 24850465242532 = true :=
  finish (i:=3118) mask leaf

end Psi094.Range34.Chunks.C1070
