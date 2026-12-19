import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2605
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9758048256
theorem step0 : Link 9758048256 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9758048256 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9758048256 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9758048256 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9758048256 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9758048256 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9758048256 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9758048256 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9758048256 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9758048256 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9758048256 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4653 (select marks 9) ⟨10729125138549741432903,10729131829856392154518,25290249677198,25290272015585,Data.p2605,true⟩) 10731427354433103963040 10731434047794431964688 25290485950936 25290508293419 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4653 ⟨10729125138549741432903,10729131829856392154518,25290249677198,25290272015585,Data.p2605,true⟩) 10731427354433103963040 10731434047794431964688 25290485950936 25290508293419 = true :=
  finish (i:=4653) mask leaf

end Psi094.Range34.Chunks.C2605
