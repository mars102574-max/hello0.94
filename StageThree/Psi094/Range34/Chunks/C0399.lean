import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0399
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5131730944
theorem step0 : Link 5131730944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5131730944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5131730944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5131730944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5131730944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5131730944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5131730944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5131730944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5131730944 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2447 (select marks 7) ⟨5642391052104266699030,5642394037447951852945,24583654745273,24583668047884,Data.p0399,true⟩) 5644688427926406956181 5644691414554430850023 24584103981472 24584117288179 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2447 ⟨5642391052104266699030,5642394037447951852945,24583654745273,24583668047884,Data.p0399,true⟩) 5644688427926406956181 5644691414554430850023 24584103981472 24584117288179 = true :=
  finish (i:=2447) mask leaf

end Psi094.Range34.Chunks.C0399
