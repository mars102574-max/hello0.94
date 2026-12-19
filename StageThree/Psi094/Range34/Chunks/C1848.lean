import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1848
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8170504192
theorem step0 : Link 8170504192 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8170504192 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8170504192 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8170504192 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8170504192 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8170504192 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8170504192 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8170504192 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8170504192 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8170504192 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8170504192 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3896 (select marks 9) ⟨8983548127010927907181,8983553351716886321850,25095020343160,25095039580875,Data.p1848,true⟩) 8985855325947274651294 8985860552458802230329 25095302519932 25095321761743 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3896 ⟨8983548127010927907181,8983553351716886321850,25095020343160,25095039580875,Data.p1848,true⟩) 8985855325947274651294 8985860552458802230329 25095302519932 25095321761743 = true :=
  finish (i:=3896) mask leaf

end Psi094.Range34.Chunks.C1848
