import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1077
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6553600000
theorem step0 : Link 6553600000 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6553600000 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6553600000 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6553600000 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6553600000 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6553600000 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6553600000 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6553600000 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6553600000 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3125 (select marks 7) ⟨7205765746568676642491,7205769687040692063310,24852562263927,24852578343626,Data.p1077,true⟩) 7208066078717589119036 7208070020710740436682 24852914048859 24852930132654 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3125 ⟨7205765746568676642491,7205769687040692063310,24852562263927,24852578343626,Data.p1077,true⟩) 7208066078717589119036 7208070020710740436682 24852914048859 24852930132654 = true :=
  finish (i:=3125) mask leaf

end Psi094.Range34.Chunks.C1077
