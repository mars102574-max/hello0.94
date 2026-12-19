import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1177
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6763315200
theorem step0 : Link 6763315200 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6763315200 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6763315200 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6763315200 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6763315200 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6763315200 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6763315200 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6763315200 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6763315200 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3225 (select marks 7) ⟨7436362059095845565251,7436366154349103987751,24887195163973,24887211653272,Data.p1177,true⟩) 7438667487738457671330 7438671584551372830751 24887536042457 24887552535852 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3225 ⟨7436362059095845565251,7436366154349103987751,24887195163973,24887211653272,Data.p1177,true⟩) 7438667487738457671330 7438671584551372830751 24887536042457 24887552535852 = true :=
  finish (i:=3225) mask leaf

end Psi094.Range34.Chunks.C1177
