import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1262
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6941573120
theorem step0 : Link 6941573120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6941573120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6941573120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6941573120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6941573120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6941573120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6941573120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6941573120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6941573120 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6941573120 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6941573120 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3310 (select marks 9) ⟨7632343733422697756726,7632347962826418537076,24915799008570,24915815846029,Data.p1262,true⟩) 7634656308714782231880 7634660539711565928555 24916131134631 24916147976186 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3310 ⟨7632343733422697756726,7632347962826418537076,24915799008570,24915815846029,Data.p1262,true⟩) 7634656308714782231880 7634660539711565928555 24916131134631 24916147976186 = true :=
  finish (i:=3310) mask leaf

end Psi094.Range34.Chunks.C1262
