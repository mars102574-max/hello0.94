import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1066
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6530531328
theorem step0 : Link 6530531328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6530531328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6530531328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6530531328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6530531328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6530531328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6530531328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6530531328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6530531328 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3114 (select marks 7) ⟨7180402830489701960862,7180406754082909639546,24848685182821,24848701217464,Data.p1066,true⟩) 7182708220889576998761 7182712146003402650693 24849038210225 24849054248964 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3114 ⟨7180402830489701960862,7180406754082909639546,24848685182821,24848701217464,Data.p1066,true⟩) 7182708220889576998761 7182712146003402650693 24849038210225 24849054248964 = true :=
  finish (i:=3114) mask leaf

end Psi094.Range34.Chunks.C1066
