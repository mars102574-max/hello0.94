import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1425
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4062183424
theorem step0 : Link 4062183424 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4062183424 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4062183424 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4062183424 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4062183424 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1937 (select marks 3) ⟨4466417955630857619912,4466420290050802333944,24326675496463,24326686710114,p1425,true⟩) 4468727873194505901167 4468730209170805408242 24327242983930 24327254201677 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1937 ⟨4466417955630857619912,4466420290050802333944,24326675496463,24326686710114,p1425,true⟩) 4468727873194505901167 4468730209170805408242 24327242983930 24327254201677 = true :=
  Parallel.done (i:=1937) mask leaf

end Psi094.Range32.Chunks.C1425
