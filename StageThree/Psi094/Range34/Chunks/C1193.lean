import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1193
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6796869632
theorem step0 : Link 6796869632 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6796869632 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6796869632 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6796869632 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6796869632 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6796869632 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6796869632 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6796869632 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6796869632 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3241 (select marks 7) ⟨7473261610238753902845,7473265730494979762552,24892636578191,24892653133026,Data.p1193,true⟩) 7475565912416550913630 7475570034236094376331 24892975774089 24892992333020 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3241 ⟨7473261610238753902845,7473265730494979762552,24892636578191,24892653133026,Data.p1193,true⟩) 7475565912416550913630 7475570034236094376331 24892975774089 24892992333020 = true :=
  finish (i:=3241) mask leaf

end Psi094.Range34.Chunks.C1193
