import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0990
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3149922304
theorem step0 : Link 3149922304 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3149922304 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3149922304 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3149922304 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3149922304 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1502 (select marks 3) ⟨3463363768819471209517,3463365554899109424930,24047023629646,24047033061537,p0990,true⟩) 3465672041632488171950 3465673828757300038186 24047755415459 24047764851446 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1502 ⟨3463363768819471209517,3463365554899109424930,24047023629646,24047033061537,p0990,true⟩) 3465672041632488171950 3465673828757300038186 24047755415459 24047764851446 = true :=
  Parallel.done (i:=1502) mask leaf

end Psi094.Range32.Chunks.C0990
