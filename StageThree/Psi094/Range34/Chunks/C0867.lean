import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0867
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6113198080
theorem step0 : Link 6113198080 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6113198080 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6113198080 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6113198080 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6113198080 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6113198080 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6113198080 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6113198080 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6113198080 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2915 (select marks 7) ⟨6721526453600453625173,6721530081000244050902,24776075852646,24776091072185,Data.p0867,true⟩) 6723833222940307384833 6723836851792326805203 24776452976418 24776468200053 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2915 ⟨6721526453600453625173,6721530081000244050902,24776075852646,24776091072185,Data.p0867,true⟩) 6723833222940307384833 6723836851792326805203 24776452976418 24776468200053 = true :=
  finish (i:=2915) mask leaf

end Psi094.Range34.Chunks.C0867
