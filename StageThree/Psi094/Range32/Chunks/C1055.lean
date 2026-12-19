import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1055
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3286237184
theorem step0 : Link 3286237184 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3286237184 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3286237184 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3286237184 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3286237184 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1567 (select marks 3) ⟨3613236994638811477817,3613238854041669151545,24093604739016,24093614437147,p1055,true⟩) 3615541179843530222300 3615543040424582388191 24094306179524 24094315881751 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1567 ⟨3613236994638811477817,3613238854041669151545,24093604739016,24093614437147,p1055,true⟩) 3615541179843530222300 3615543040424582388191 24094306179524 24094315881751 = true :=
  Parallel.done (i:=1567) mask leaf

end Psi094.Range32.Chunks.C1055
