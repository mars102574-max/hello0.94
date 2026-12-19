import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0905
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6192889856
theorem step0 : Link 6192889856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6192889856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6192889856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6192889856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6192889856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6192889856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6192889856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6192889856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6192889856 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2953 (select marks 7) ⟨6809177375360568122287,6809181058279541465200,24790316393717,24790331768904,Data.p0905,true⟩) 6811488346030152679737 6811492030417362046917 24790688665347 24790704044630 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2953 ⟨6809177375360568122287,6809181058279541465200,24790316393717,24790331768904,Data.p0905,true⟩) 6811488346030152679737 6811492030417362046917 24790688665347 24790704044630 = true :=
  finish (i:=2953) mask leaf

end Psi094.Range34.Chunks.C0905
