import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0619
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5593104384
theorem step0 : Link 5593104384 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5593104384 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5593104384 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5593104384 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5593104384 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5593104384 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5593104384 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5593104384 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5593104384 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2667 (select marks 7) ⟨6149667308048801633009,6149670585641442900693,24678312762334,24678326966065,Data.p0619,true⟩) 6151976020486427101186 6151979299445799597264 24678724947905 24678739155732 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2667 ⟨6149667308048801633009,6149670585641442900693,24678312762334,24678326966065,Data.p0619,true⟩) 6151976020486427101186 6151979299445799597264 24678724947905 24678739155732 = true :=
  finish (i:=2667) mask leaf

end Psi094.Range34.Chunks.C0619
