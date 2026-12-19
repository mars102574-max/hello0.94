import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0616
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5586812928
theorem step0 : Link 5586812928 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5586812928 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5586812928 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5586812928 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5586812928 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5586812928 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5586812928 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5586812928 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5586812928 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2664 (select marks 7) ⟨6142752704666710338125,6142755978167863312931,24677075277671,24677089469114,Data.p0616,true⟩) 6145059660314592687257 6145062935180497210289 24677487927332 24677502122871 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2664 ⟨6142752704666710338125,6142755978167863312931,24677075277671,24677089469114,Data.p0616,true⟩) 6145059660314592687257 6145062935180497210289 24677487927332 24677502122871 = true :=
  finish (i:=2664) mask leaf

end Psi094.Range34.Chunks.C0616
