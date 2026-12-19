import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0529
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5404360704
theorem step0 : Link 5404360704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5404360704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5404360704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5404360704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5404360704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5404360704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5404360704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5404360704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5404360704 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2577 (select marks 7) ⟨5942138240526557136761,5942141396600376940249,24640568605814,24640582440905,Data.p0529,true⟩) 5944443040672069662891 5944446198079232273812 24640995183992 24641009023179 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2577 ⟨5942138240526557136761,5942141396600376940249,24640568605814,24640582440905,Data.p0529,true⟩) 5944443040672069662891 5944446198079232273812 24640995183992 24641009023179 = true :=
  finish (i:=2577) mask leaf

end Psi094.Range34.Chunks.C0529
