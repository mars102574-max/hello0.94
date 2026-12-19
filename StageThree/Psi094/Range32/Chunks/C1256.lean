import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1256
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3707764736
theorem step0 : Link 3707764736 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3707764736 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3707764736 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3707764736 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3707764736 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1768 (select marks 3) ⟨4076742587380311368513,4076744690664814937018,24226299924618,24226310446045,p1256,true⟩) 4079045253952660823163 4079047358593742733291 24226921642138 24226932167661 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1768 ⟨4076742587380311368513,4076744690664814937018,24226299924618,24226310446045,p1256,true⟩) 4079045253952660823163 4079047358593742733291 24226921642138 24226932167661 = true :=
  Parallel.done (i:=1768) mask leaf

end Psi094.Range32.Chunks.C1256
