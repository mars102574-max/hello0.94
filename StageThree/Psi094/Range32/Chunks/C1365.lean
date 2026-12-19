import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1365
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3936354304
theorem step0 : Link 3936354304 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3936354304 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3936354304 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3936354304 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3936354304 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1877 (select marks 3) ⟨4328070393032291556081,4328072641212824829307,24292078818629,24292089786520,p1365,true⟩) 4330381309947331487191 4330383559634745773680 24292664441603 24292675413590 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1877 ⟨4328070393032291556081,4328072641212824829307,24292078818629,24292089786520,p1365,true⟩) 4330381309947331487191 4330383559634745773680 24292664441603 24292675413590 = true :=
  Parallel.done (i:=1877) mask leaf

end Psi094.Range32.Chunks.C1365
