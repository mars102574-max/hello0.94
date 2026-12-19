import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1468
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4152360960
theorem step0 : Link 4152360960 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4152360960 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4152360960 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4152360960 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4152360960 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1980 (select marks 3) ⟨4565574522032380389010,4565576917624704472734,24350816775806,24350828165585,p1468,true⟩) 4567877149024869823535 4567879546466064511674 24351371942104 24351383335979 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1980 ⟨4565574522032380389010,4565576917624704472734,24350816775806,24350828165585,p1468,true⟩) 4567877149024869823535 4567879546466064511674 24351371942104 24351383335979 = true :=
  Parallel.done (i:=1980) mask leaf

end Psi094.Range32.Chunks.C1468
