import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1302
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3804233728
theorem step0 : Link 3804233728 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3804233728 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3804233728 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3804233728 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3804233728 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1814 (select marks 3) ⟨4182831355593156342262,4182833519254866300597,24254541196701,24254551906544,p1302,true⟩) 4185135638410480378351 4185137803479426809404 24255147152780 24255157866719 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1814 ⟨4182831355593156342262,4182833519254866300597,24254541196701,24254551906544,p1302,true⟩) 4185135638410480378351 4185137803479426809404 24255147152780 24255157866719 = true :=
  Parallel.done (i:=1814) mask leaf

end Psi094.Range32.Chunks.C1302
