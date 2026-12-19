import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1310
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3821010944
theorem step0 : Link 3821010944 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3821010944 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3821010944 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3821010944 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3821010944 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1822 (select marks 3) ⟨4201281903866494688111,4201284077814530692185,24259379520321,24259390262932,p1310,true⟩) 4203587944188530386445 4203590119383732235346 24259982816510 24259993563217 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1822 ⟨4201281903866494688111,4201284077814530692185,24259379520321,24259390262932,p1310,true⟩) 4203587944188530386445 4203590119383732235346 24259982816510 24259993563217 = true :=
  Parallel.done (i:=1822) mask leaf

end Psi094.Range32.Chunks.C1310
