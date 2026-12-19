import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0918
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6220152832
theorem step0 : Link 6220152832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6220152832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6220152832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6220152832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6220152832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6220152832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6220152832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6220152832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6220152832 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2966 (select marks 7) ⟨6839156374662726906797,6839160076651243155003,24795146121055,24795161549490,Data.p0918,true⟩) 6841460865137504497345 6841464568594241880217 24795516761280 24795532193811 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2966 ⟨6839156374662726906797,6839160076651243155003,24795146121055,24795161549490,Data.p0918,true⟩) 6841460865137504497345 6841464568594241880217 24795516761280 24795532193811 = true :=
  finish (i:=2966) mask leaf

end Psi094.Range34.Chunks.C0918
