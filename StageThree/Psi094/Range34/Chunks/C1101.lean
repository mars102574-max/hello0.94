import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1101
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6603931648
theorem step0 : Link 6603931648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6603931648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6603931648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6603931648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6603931648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6603931648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6603931648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6603931648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6603931648 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3149 (select marks 7) ⟨7261121555303845221935,7261125532611955084989,24860974192245,24860990370248,Data.p1101,true⟩) 7263427203099744447223 7263431181940026234356 24861323296467 24861339478566 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3149 ⟨7261121555303845221935,7261125532611955084989,24860974192245,24860990370248,Data.p1101,true⟩) 7263427203099744447223 7263431181940026234356 24861323296467 24861339478566 = true :=
  finish (i:=3149) mask leaf

end Psi094.Range34.Chunks.C1101
