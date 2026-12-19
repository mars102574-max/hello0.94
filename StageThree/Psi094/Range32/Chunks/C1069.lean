import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1069
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3315597312
theorem step0 : Link 3315597312 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3315597312 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3315597312 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3315597312 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3315597312 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1581 (select marks 3) ⟨3645508119868824572135,3645509995089229782093,24103384416671,24103394172146,p1069,true⟩) 3647818920393935245289 3647820796795878920351 24104079647750 24104089407321 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1581 ⟨3645508119868824572135,3645509995089229782093,24103384416671,24103394172146,p1069,true⟩) 3647818920393935245289 3647820796795878920351 24104079647750 24104089407321 = true :=
  Parallel.done (i:=1581) mask leaf

end Psi094.Range32.Chunks.C1069
