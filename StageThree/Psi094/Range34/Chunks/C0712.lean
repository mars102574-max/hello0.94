import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0712
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5788139520
theorem step0 : Link 5788139520 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5788139520 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5788139520 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5788139520 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5788139520 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5788139520 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5788139520 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5788139520 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5788139520 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2760 (select marks 7) ⟨6364131396025013888289,6364134802397920847800,24715999869324,24716014453983,Data.p0712,true⟩) 6366442039286353549149 6366445447059645283016 24716398168461 24716412757216 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2760 ⟨6364131396025013888289,6364134802397920847800,24715999869324,24716014453983,Data.p0712,true⟩) 6366442039286353549149 6366445447059645283016 24716398168461 24716412757216 = true :=
  finish (i:=2760) mask leaf

end Psi094.Range34.Chunks.C0712
