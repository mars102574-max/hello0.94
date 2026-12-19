import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1042
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3258974208
theorem step0 : Link 3258974208 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3258974208 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3258974208 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3258974208 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3258974208 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1554 (select marks 3) ⟨3583271020805457398620,3583272865117600516296,24084445055364,24084454700247,p1042,true⟩) 3585581427214279679816 3585583272685031470673 24085152361915 24085162010894 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1554 ⟨3583271020805457398620,3583272865117600516296,24084445055364,24084454700247,p1042,true⟩) 3585581427214279679816 3585583272685031470673 24085152361915 24085162010894 = true :=
  Parallel.done (i:=1554) mask leaf

end Psi094.Range32.Chunks.C1042
