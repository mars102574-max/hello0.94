import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1445
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4104126464
theorem step0 : Link 4104126464 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4104126464 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4104126464 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4104126464 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4104126464 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1957 (select marks 3) ⟨4512517299713819525818,4512519662816052887840,24337969965764,24337981261335,p1445,true⟩) 4514823969498736696879 4514826333952491759662 24338531655119 24338542954786 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1957 ⟨4512517299713819525818,4512519662816052887840,24337969965764,24337981261335,p1445,true⟩) 4514823969498736696879 4514826333952491759662 24338531655119 24338542954786 = true :=
  Parallel.done (i:=1957) mask leaf

end Psi094.Range32.Chunks.C1445
