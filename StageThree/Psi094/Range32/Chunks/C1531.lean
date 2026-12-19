import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1531
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4284481536
theorem step0 : Link 4284481536 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4284481536 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4284481536 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4284481536 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4284481536 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2043 (select marks 3) ⟨4710831953118086944792,4710834444010089942816,24385256044089,24385267691916,p1531,true⟩) 4713143920342379650083 4713146412388712300308 24385794094832 24385805746755 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2043 ⟨4710831953118086944792,4710834444010089942816,24385256044089,24385267691916,p1531,true⟩) 4713143920342379650083 4713146412388712300308 24385794094832 24385805746755 = true :=
  Parallel.done (i:=2043) mask leaf

end Psi094.Range32.Chunks.C1531
