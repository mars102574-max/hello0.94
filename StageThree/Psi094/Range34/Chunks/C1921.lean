import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1921
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8323596288
theorem step0 : Link 8323596288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8323596288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8323596288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8323596288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8323596288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8323596288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8323596288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8323596288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8323596288 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8323596288 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8323596288 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3969 (select marks 9) ⟨9151900875271915527423,9151906232491574525905,25115431259575,25115450796298,Data.p1921,true⟩) 9154207338474326766624 9154212697526139371209 25115708247005 25115727787824 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3969 ⟨9151900875271915527423,9151906232491574525905,25115431259575,25115450796298,Data.p1921,true⟩) 9154207338474326766624 9154212697526139371209 25115708247005 25115727787824 = true :=
  finish (i:=3969) mask leaf

end Psi094.Range34.Chunks.C1921
