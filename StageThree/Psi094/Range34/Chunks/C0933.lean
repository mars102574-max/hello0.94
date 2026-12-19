import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0933
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6251610112
theorem step0 : Link 6251610112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6251610112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6251610112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6251610112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6251610112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6251610112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6251610112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6251610112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6251610112 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2981 (select marks 7) ⟨6873719882716302331007,6873723606762332446355,24800692648015,24800708137890,Data.p0933,true⟩) 6876038690308667006837 6876042415836817013237 24801061423525 24801076917496 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2981 ⟨6873719882716302331007,6873723606762332446355,24800692648015,24800708137890,Data.p0933,true⟩) 6876038690308667006837 6876042415836817013237 24801061423525 24801076917496 = true :=
  finish (i:=2981) mask leaf

end Psi094.Range34.Chunks.C0933
