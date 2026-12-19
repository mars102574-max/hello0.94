import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2418
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9365880832
theorem step0 : Link 9365880832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9365880832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9365880832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9365880832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9365880832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9365880832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9365880832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9365880832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9365880832 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9365880832 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9365880832 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4466 (select marks 9) ⟨10297888823724605094433,10297895133630840899163,25245149262259,25245170834694,Data.p2418,true⟩) 10300191646964345161987 10300197958888879895305 25245395428236 25245417004767 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4466 ⟨10297888823724605094433,10297895133630840899163,25245149262259,25245170834694,Data.p2418,true⟩) 10300191646964345161987 10300197958888879895305 25245395428236 25245417004767 = true :=
  finish (i:=4466) mask leaf

end Psi094.Range34.Chunks.C2418
