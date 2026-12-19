import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1324
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3850371072
theorem step0 : Link 3850371072 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3850371072 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3850371072 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3850371072 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3850371072 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1836 (select marks 3) ⟨4233546433408743224038,4233548626109924276391,24267795691185,24267806491140,p1324,true⟩) 4235853673785402344809 4235855867919944698370 24268394388296 24268405192347 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1836 ⟨4233546433408743224038,4233548626109924276391,24267795691185,24267806491140,p1324,true⟩) 4235853673785402344809 4235855867919944698370 24268394388296 24268405192347 = true :=
  Parallel.done (i:=1836) mask leaf

end Psi094.Range32.Chunks.C1324
