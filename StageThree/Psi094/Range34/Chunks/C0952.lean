import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0952
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6291456000
theorem step0 : Link 6291456000 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6291456000 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6291456000 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6291456000 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6291456000 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6291456000 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6291456000 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6291456000 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6291456000 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3000 (select marks 7) ⟨6917560963392282594248,6917564715531097816556,24807678319021,24807693886720,Data.p0952,true⟩) 6919866345516452892447 6919870099135941589673 24808044759325 24808060331120 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3000 ⟨6917560963392282594248,6917564715531097816556,24807678319021,24807693886720,Data.p0952,true⟩) 6919866345516452892447 6919870099135941589673 24808044759325 24808060331120 = true :=
  finish (i:=3000) mask leaf

end Psi094.Range34.Chunks.C0952
