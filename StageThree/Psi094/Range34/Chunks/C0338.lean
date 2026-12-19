import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0338
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5003804672
theorem step0 : Link 5003804672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5003804672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5003804672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5003804672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5003804672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5003804672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5003804672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5003804672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5003804672 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2386 (select marks 7) ⟨5501720003545547204636,5501722910778915086304,24555898317663,24555911370418,Data.p0338,true⟩) 5504028500648396059784 5504031409151329897108 24556359036607 24556372093458 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2386 ⟨5501720003545547204636,5501722910778915086304,24555898317663,24555911370418,Data.p0338,true⟩) 5504028500648396059784 5504031409151329897108 24556359036607 24556372093458 = true :=
  finish (i:=2386) mask leaf

end Psi094.Range34.Chunks.C0338
