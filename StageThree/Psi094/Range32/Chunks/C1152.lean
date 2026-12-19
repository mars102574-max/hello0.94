import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1152
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3489660928
theorem step0 : Link 3489660928 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3489660928 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3489660928 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3489660928 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3489660928 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1664 (select marks 3) ⟨3836911755397593391352,3836913728965649484070,24159642695274,24159652790717,p1152,true⟩) 3839216713377815119840 3839218688199297517152 24160303258639 24160313358178 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1664 ⟨3836911755397593391352,3836913728965649484070,24159642695274,24159652790717,p1152,true⟩) 3839216713377815119840 3839218688199297517152 24160303258639 24160313358178 = true :=
  Parallel.done (i:=1664) mask leaf

end Psi094.Range32.Chunks.C1152
