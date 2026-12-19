import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1173
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3533701120
theorem step0 : Link 3533701120 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3533701120 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3533701120 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3533701120 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3533701120 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1685 (select marks 3) ⟨3885347183913596620970,3885349183565219201033,24173431864278,24173442045737,p1173,true⟩) 3887653940445181666918 3887655941371015335381 24174084197513 24174094383068 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1685 ⟨3885347183913596620970,3885349183565219201033,24173431864278,24173442045737,p1173,true⟩) 3887653940445181666918 3887655941371015335381 24174084197513 24174094383068 = true :=
  Parallel.done (i:=1685) mask leaf

end Psi094.Range32.Chunks.C1173
