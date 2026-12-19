import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1248
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3690987520
theorem step0 : Link 3690987520 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3690987520 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3690987520 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3690987520 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3690987520 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1760 (select marks 3) ⟨4058297054531133580171,4058299147582967405025,24221313487878,24221323976537,p1248,true⟩) 4060604152060444198435 4060606246608744182901 24221938030594 24221948523349 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1760 ⟨4058297054531133580171,4058299147582967405025,24221313487878,24221323976537,p1248,true⟩) 4060604152060444198435 4060606246608744182901 24221938030594 24221948523349 = true :=
  Parallel.done (i:=1760) mask leaf

end Psi094.Range32.Chunks.C1248
