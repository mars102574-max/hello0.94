import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0903
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6188695552
theorem step0 : Link 6188695552 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6188695552 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6188695552 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6188695552 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6188695552 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6188695552 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6188695552 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6188695552 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6188695552 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2951 (select marks 7) ⟨6804555699419788634930,6804559379404825717091,24789571472109,24789586839104,Data.p0903,true⟩) 6806869054804309040068 6806872736257518802883 24789943996000 24789959367091 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2951 ⟨6804555699419788634930,6804559379404825717091,24789571472109,24789586839104,Data.p0903,true⟩) 6806869054804309040068 6806872736257518802883 24789943996000 24789959367091 = true :=
  finish (i:=2951) mask leaf

end Psi094.Range34.Chunks.C0903
