import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0991
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3152019456
theorem step0 : Link 3152019456 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3152019456 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3152019456 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3152019456 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3152019456 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1503 (select marks 3) ⟨3465672041632488171950,3465673828757300038186,24047755415459,24047764851446,p0991,true⟩) 3467979999906824807665 3467981788077214649044 24048486714545 24048496154628 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1503 ⟨3465672041632488171950,3465673828757300038186,24047755415459,24047764851446,p0991,true⟩) 3467979999906824807665 3467981788077214649044 24048486714545 24048496154628 = true :=
  Parallel.done (i:=1503) mask leaf

end Psi094.Range32.Chunks.C0991
