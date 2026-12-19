import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2399
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9326034944
theorem step0 : Link 9326034944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9326034944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9326034944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9326034944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9326034944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9326034944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9326034944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9326034944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9326034944 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9326034944 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9326034944 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4447 (select marks 9) ⟨10254096044296209338078,10254102316187900650423,25240461606474,25240483101085,Data.p2399,true⟩) 10256397316761879631610 10256403590649338669301 25240708824095 25240730322802 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4447 ⟨10254096044296209338078,10254102316187900650423,25240461606474,25240483101085,Data.p2399,true⟩) 10256397316761879631610 10256403590649338669301 25240708824095 25240730322802 = true :=
  finish (i:=4447) mask leaf

end Psi094.Range34.Chunks.C2399
