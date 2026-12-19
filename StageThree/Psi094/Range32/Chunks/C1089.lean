import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1089
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3357540352
theorem step0 : Link 3357540352 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3357540352 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3357540352 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3357540352 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3357540352 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1601 (select marks 3) ⟨3691626631571225814478,3691628530182688243941,24117206193803,24117216031198,p1089,true⟩) 3693927843631886286314 3693929743341989772661 24117892742600 24117902584091 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1601 ⟨3691626631571225814478,3691628530182688243941,24117206193803,24117216031198,p1089,true⟩) 3693927843631886286314 3693929743341989772661 24117892742600 24117902584091 = true :=
  Parallel.done (i:=1601) mask leaf

end Psi094.Range32.Chunks.C1089
