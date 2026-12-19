import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0888
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6157238272
theorem step0 : Link 6157238272 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6157238272 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6157238272 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6157238272 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6157238272 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6157238272 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6157238272 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6157238272 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6157238272 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2936 (select marks 7) ⟨6769970159599558521370,6769973817668559460591,24783968414579,24783983720134,Data.p0888,true⟩) 6772276486390416932407 6772280145918326879153 24784342841380 24784358151031 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2936 ⟨6769970159599558521370,6769973817668559460591,24783968414579,24783983720134,Data.p0888,true⟩) 6772276486390416932407 6772280145918326879153 24784342841380 24784358151031 = true :=
  finish (i:=2936) mask leaf

end Psi094.Range34.Chunks.C0888
