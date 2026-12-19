import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2661
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9875488768
theorem step0 : Link 9875488768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9875488768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9875488768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9875488768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9875488768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9875488768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9875488768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9875488768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9875488768 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9875488768 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9875488768 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4709 (select marks 9) ⟨10858256103049825984567,10858262911177024648713,25303403430850,25303425998613,Data.p2661,true⟩) 10860560431363823962287 10860567241586693569086 25303636895057 25303659466916 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4709 ⟨10858256103049825984567,10858262911177024648713,25303403430850,25303425998613,Data.p2661,true⟩) 10860560431363823962287 10860567241586693569086 25303636895057 25303659466916 = true :=
  finish (i:=4709) mask leaf

end Psi094.Range34.Chunks.C2661
