import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1067
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6532628480
theorem step0 : Link 6532628480 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6532628480 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6532628480 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6532628480 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6532628480 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6532628480 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6532628480 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6532628480 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6532628480 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3115 (select marks 7) ⟨7182708220889576998761,7182712146003402650693,24849038210225,24849054248964,Data.p1067,true⟩) 7185010724259029573241 7185014650892727989388 24849391124310 24849407167145 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3115 ⟨7182708220889576998761,7182712146003402650693,24849038210225,24849054248964,Data.p1067,true⟩) 7185010724259029573241 7185014650892727989388 24849391124310 24849407167145 = true :=
  finish (i:=3115) mask leaf

end Psi094.Range34.Chunks.C1067
