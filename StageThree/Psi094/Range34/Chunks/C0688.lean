import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0688
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5737807872
theorem step0 : Link 5737807872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5737807872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5737807872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5737807872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5737807872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5737807872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5737807872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5737807872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5737807872 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2736 (select marks 7) ⟨6308804073704825635472,6308807446654248946979,24706397146379,24706411632734,Data.p0688,true⟩) 6311110755798614596222 6311114130137352184544 24706798938753 24706813429204 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2736 ⟨6308804073704825635472,6308807446654248946979,24706397146379,24706411632734,Data.p0688,true⟩) 6311110755798614596222 6311114130137352184544 24706798938753 24706813429204 = true :=
  finish (i:=2736) mask leaf

end Psi094.Range34.Chunks.C0688
