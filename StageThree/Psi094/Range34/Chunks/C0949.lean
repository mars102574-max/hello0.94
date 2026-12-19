import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0949
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6285164544
theorem step0 : Link 6285164544 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6285164544 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6285164544 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6285164544 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6285164544 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6285164544 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6285164544 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6285164544 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6285164544 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2997 (select marks 7) ⟨6910640903518176907545,6910644651214557181244,24806578264772,24806593820183,Data.p0949,true⟩) 6912956155768651478409 6912959904950989303598 24806945071824 24806960631331 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2997 ⟨6910640903518176907545,6910644651214557181244,24806578264772,24806593820183,Data.p0949,true⟩) 6912956155768651478409 6912959904950989303598 24806945071824 24806960631331 = true :=
  finish (i:=2997) mask leaf

end Psi094.Range34.Chunks.C0949
