import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1116
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6635388928
theorem step0 : Link 6635388928 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6635388928 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6635388928 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6635388928 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6635388928 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6635388928 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6635388928 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6635388928 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6635388928 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3164 (select marks 7) ⟨7295708079154184543983,7295712079764323763903,24866199152437,24866215391880,Data.p1116,true⟩) 7298016387219522060005 7298020389369782395716 24866546601864 24866562845403 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3164 ⟨7295708079154184543983,7295712079764323763903,24866199152437,24866215391880,Data.p1116,true⟩) 7298016387219522060005 7298020389369782395716 24866546601864 24866562845403 = true :=
  finish (i:=3164) mask leaf

end Psi094.Range34.Chunks.C1116
