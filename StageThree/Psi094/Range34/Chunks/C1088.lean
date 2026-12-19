import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1088
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6576668672
theorem step0 : Link 6576668672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6576668672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6576668672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6576668672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6576668672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6576668672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6576668672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6576668672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6576668672 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3136 (select marks 7) ⟨7231126250716146471433,7231130208110841529791,24856425721543,24856441846298,Data.p1088,true⟩) 7233439803693140605798 7233443762622449190229 24856776272725 24856792401576 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3136 ⟨7231126250716146471433,7231130208110841529791,24856425721543,24856441846298,Data.p1088,true⟩) 7233439803693140605798 7233443762622449190229 24856776272725 24856792401576 = true :=
  finish (i:=3136) mask leaf

end Psi094.Range34.Chunks.C1088
