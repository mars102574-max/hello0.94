import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1053
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3282042880
theorem step0 : Link 3282042880 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3282042880 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3282042880 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3282042880 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3282042880 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1565 (select marks 3) ⟨3608622878500638107059,3608624735829282994525,24092200514096,24092210204035,p1053,true⟩) 3610926066163610401387 3610927924570714074596 24092902850733 24092912544768 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1565 ⟨3608622878500638107059,3608624735829282994525,24092200514096,24092210204035,p1053,true⟩) 3610926066163610401387 3610927924570714074596 24092902850733 24092912544768 = true :=
  Parallel.done (i:=1565) mask leaf

end Psi094.Range32.Chunks.C1053
