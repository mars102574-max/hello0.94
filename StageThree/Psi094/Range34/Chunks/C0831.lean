import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0831
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6037700608
theorem step0 : Link 6037700608 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6037700608 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6037700608 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6037700608 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6037700608 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6037700608 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6037700608 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6037700608 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6037700608 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2879 (select marks 7) ⟨6638519235159248877864,6638522810442547803138,24762412522455,24762427594538,Data.p0831,true⟩) 6640821637248683863351 6640825213968871075314 24762794361125 24762809437304 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2879 ⟨6638519235159248877864,6638522810442547803138,24762412522455,24762427594538,Data.p0831,true⟩) 6640821637248683863351 6640825213968871075314 24762794361125 24762809437304 = true :=
  finish (i:=2879) mask leaf

end Psi094.Range34.Chunks.C0831
