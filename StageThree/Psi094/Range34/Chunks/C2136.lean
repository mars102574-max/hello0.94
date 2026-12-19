import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2136
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8774483968
theorem step0 : Link 8774483968 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8774483968 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8774483968 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8774483968 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8774483968 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8774483968 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8774483968 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8774483968 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8774483968 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8774483968 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8774483968 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4184 (select marks 9) ⟨9647634184424172839334,9647639943206058589385,25173433861040,25173454278403,Data.p2136,true⟩) 9649930957576488606340 9649936718254144572456 25173696616700 25173717038159 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4184 ⟨9647634184424172839334,9647639943206058589385,25173433861040,25173454278403,Data.p2136,true⟩) 9649930957576488606340 9649936718254144572456 25173696616700 25173717038159 = true :=
  finish (i:=4184) mask leaf

end Psi094.Range34.Chunks.C2136
