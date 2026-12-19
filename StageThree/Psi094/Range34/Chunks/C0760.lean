import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0760
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5888802816
theorem step0 : Link 5888802816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5888802816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5888802816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5888802816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5888802816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5888802816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5888802816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5888802816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5888802816 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2808 (select marks 7) ⟨6474804521685031426516,6474807995608600774470,24734957316419,24734972097686,Data.p0760,true⟩) 6477110852085220459905 6477114327422848715278 24735348808191 24735363593554 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2808 ⟨6474804521685031426516,6474807995608600774470,24734957316419,24734972097686,Data.p0760,true⟩) 6477110852085220459905 6477114327422848715278 24735348808191 24735363593554 = true :=
  finish (i:=2808) mask leaf

end Psi094.Range34.Chunks.C0760
