import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1309
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3818913792
theorem step0 : Link 3818913792 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3818913792 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3818913792 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3818913792 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3818913792 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1821 (select marks 3) ⟨4198978686471557598104,4198980859174218420950,24258775892932,24258786631447,p1309,true⟩) 4201281903866494688111 4201284077814530692185 24259379520321 24259390262932 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1821 ⟨4198978686471557598104,4198980859174218420950,24258775892932,24258786631447,p1309,true⟩) 4201281903866494688111 4201284077814530692185 24259379520321 24259390262932 = true :=
  Parallel.done (i:=1821) mask leaf

end Psi094.Range32.Chunks.C1309
