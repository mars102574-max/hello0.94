import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0550
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5448400896
theorem step0 : Link 5448400896 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5448400896 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5448400896 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5448400896 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5448400896 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5448400896 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5448400896 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5448400896 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5448400896 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2598 (select marks 7) ⟨5990558672413345711035,5990561856643522049552,24649492175345,24649506096452,Data.p0550,true⟩) 5992867388323981540183 5992870573897043014203 24649915306071 24649929231274 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2598 ⟨5990558672413345711035,5990561856643522049552,24649492175345,24649506096452,Data.p0550,true⟩) 5992867388323981540183 5992870573897043014203 24649915306071 24649929231274 = true :=
  finish (i:=2598) mask leaf

end Psi094.Range34.Chunks.C0550
