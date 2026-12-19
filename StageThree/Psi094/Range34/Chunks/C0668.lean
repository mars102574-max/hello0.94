import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0668
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5695864832
theorem step0 : Link 5695864832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5695864832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5695864832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5695864832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5695864832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5695864832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5695864832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5695864832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5695864832 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2716 (select marks 7) ⟨6262695690345061050862,6262699035421519004771,24698330310143,24698344714578,Data.p0668,true⟩) 6264997186017173538973 6265000532473048229429 24698735060700 24698749469231 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2716 ⟨6262695690345061050862,6262699035421519004771,24698330310143,24698344714578,Data.p0668,true⟩) 6264997186017173538973 6265000532473048229429 24698735060700 24698749469231 = true :=
  finish (i:=2716) mask leaf

end Psi094.Range34.Chunks.C0668
