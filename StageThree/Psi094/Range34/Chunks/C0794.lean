import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0794
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5960105984
theorem step0 : Link 5960105984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5960105984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5960105984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5960105984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5960105984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5960105984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5960105984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5960105984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5960105984 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2842 (select marks 7) ⟨6553199002292976768762,6553202524581925176127,24748190451696,24748205372227,Data.p0794,true⟩) 6555499748194734575161 6555503271906355057194 24748577260685 24748592185312 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2842 ⟨6553199002292976768762,6553202524581925176127,24748190451696,24748205372227,Data.p0794,true⟩) 6555499748194734575161 6555503271906355057194 24748577260685 24748592185312 = true :=
  finish (i:=2842) mask leaf

end Psi094.Range34.Chunks.C0794
