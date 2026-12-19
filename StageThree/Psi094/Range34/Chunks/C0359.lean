import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0359
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5047844864
theorem step0 : Link 5047844864 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5047844864 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5047844864 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5047844864 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5047844864 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5047844864 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5047844864 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5047844864 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5047844864 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2407 (select marks 7) ⟨5550151532165272393045,5550154466105938061127,24565533104967,24565546243738,Data.p0359,true⟩) 5552455321491897540470 5552458256706748402830 24565989805155 24566002948022 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2407 ⟨5550151532165272393045,5550154466105938061127,24565533104967,24565546243738,Data.p0359,true⟩) 5552455321491897540470 5552458256706748402830 24565989805155 24566002948022 = true :=
  finish (i:=2407) mask leaf

end Psi094.Range34.Chunks.C0359
