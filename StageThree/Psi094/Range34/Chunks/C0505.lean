import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0505
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5354029056
theorem step0 : Link 5354029056 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5354029056 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5354029056 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5354029056 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5354029056 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5354029056 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5354029056 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5354029056 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5354029056 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2553 (select marks 7) ⟨5886808241523717063032,5886811365622990539915,24630280762130,24630294498917,Data.p0505,true⟩) 5889111550022910153109 5889114675446330311559 24630711349683 24630725090566 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2553 ⟨5886808241523717063032,5886811365622990539915,24630280762130,24630294498917,Data.p0505,true⟩) 5889111550022910153109 5889114675446330311559 24630711349683 24630725090566 = true :=
  finish (i:=2553) mask leaf

end Psi094.Range34.Chunks.C0505
