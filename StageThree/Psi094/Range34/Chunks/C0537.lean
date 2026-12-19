import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0537
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5421137920
theorem step0 : Link 5421137920 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5421137920 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5421137920 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5421137920 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5421137920 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5421137920 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5421137920 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5421137920 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5421137920 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2585 (select marks 7) ⟨5960587947815637425171,5960591114572267399472,24643976606151,24643990474010,Data.p0537,true⟩) 5962889111309811870721 5962892279400386784791 24644401864412 24644415736367 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2585 ⟨5960587947815637425171,5960591114572267399472,24643976606151,24643990474010,Data.p0537,true⟩) 5962889111309811870721 5962892279400386784791 24644401864412 24644415736367 = true :=
  finish (i:=2585) mask leaf

end Psi094.Range34.Chunks.C0537
