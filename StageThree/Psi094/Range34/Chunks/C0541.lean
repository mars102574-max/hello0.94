import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0541
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5429526528
theorem step0 : Link 5429526528 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5429526528 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5429526528 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5429526528 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5429526528 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5429526528 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5429526528 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5429526528 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5429526528 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2589 (select marks 7) ⟨5969805236270312848921,5969808408372234336381,24645676653205,24645690537448,Data.p0541,true⟩) 5972107803069426741983 5972110976507545900424 24646101254565 24646115142904 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2589 ⟨5969805236270312848921,5969808408372234336381,24645676653205,24645690537448,Data.p0541,true⟩) 5972107803069426741983 5972110976507545900424 24646101254565 24646115142904 = true :=
  finish (i:=2589) mask leaf

end Psi094.Range34.Chunks.C0541
