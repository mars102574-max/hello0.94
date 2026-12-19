import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0689
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5739905024
theorem step0 : Link 5739905024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5739905024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5739905024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5739905024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5739905024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5739905024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5739905024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5739905024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5739905024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2737 (select marks 7) ⟨6311110755798614596222,6311114130137352184544,24706798938753,24706813429204,Data.p0689,true⟩) 6313421724962192630450 6313425100693485338460 24707200584352 24707215078899 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2737 ⟨6311110755798614596222,6311114130137352184544,24706798938753,24706813429204,Data.p0689,true⟩) 6313421724962192630450 6313425100693485338460 24707200584352 24707215078899 = true :=
  finish (i:=2737) mask leaf

end Psi094.Range34.Chunks.C0689
