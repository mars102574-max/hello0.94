import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1525
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4271898624
theorem step0 : Link 4271898624 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4271898624 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4271898624 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4271898624 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4271898624 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2037 (select marks 3) ⟨4696981242665605621851,4696983723941240530811,24382022198618,24382033821869,p1525,true⟩) 4699289233715521807882 4699291716410851157136 24382561833806 24382573461153 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2037 ⟨4696981242665605621851,4696983723941240530811,24382022198618,24382033821869,p1525,true⟩) 4699289233715521807882 4699291716410851157136 24382561833806 24382573461153 = true :=
  Parallel.done (i:=2037) mask leaf

end Psi094.Range32.Chunks.C1525
