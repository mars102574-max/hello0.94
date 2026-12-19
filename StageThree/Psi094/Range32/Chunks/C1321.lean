import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1321
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3844079616
theorem step0 : Link 3844079616 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3844079616 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3844079616 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3844079616 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3844079616 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1833 (select marks 3) ⟨4226638598717913222445,4226640787284960692180,24265997641356,24266008429023,p1321,true⟩) 4228942501482185833626 4228944691652229157500 24266597318070 24266608109833 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1833 ⟨4226638598717913222445,4226640787284960692180,24265997641356,24266008429023,p1321,true⟩) 4228942501482185833626 4228944691652229157500 24266597318070 24266608109833 = true :=
  Parallel.done (i:=1833) mask leaf

end Psi094.Range32.Chunks.C1321
