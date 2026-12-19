import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1153
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3491758080
theorem step0 : Link 3491758080 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3491758080 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3491758080 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3491758080 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3491758080 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1665 (select marks 3) ⟨3839216713377815119840,3839218688199297517152,24160303258639,24160313358178,p1153,true⟩) 3841516225664851518965 3841518201738359264722 24160963425388 24160973529023 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1665 ⟨3839216713377815119840,3839218688199297517152,24160303258639,24160313358178,p1153,true⟩) 3841516225664851518965 3841518201738359264722 24160963425388 24160973529023 = true :=
  Parallel.done (i:=1665) mask leaf

end Psi094.Range32.Chunks.C1153
