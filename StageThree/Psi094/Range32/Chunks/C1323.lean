import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1323
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3848273920
theorem step0 : Link 3848273920 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3848273920 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3848273920 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3848273920 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3848273920 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1835 (select marks 3) ⟨4231240875851307766114,4231243067120823637354,24267196667894,24267207463753,p1323,true⟩) 4233546433408743224038 4233548626109924276391 24267795691185 24267806491140 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1835 ⟨4231240875851307766114,4231243067120823637354,24267196667894,24267207463753,p1323,true⟩) 4233546433408743224038 4233548626109924276391 24267795691185 24267806491140 = true :=
  Parallel.done (i:=1835) mask leaf

end Psi094.Range32.Chunks.C1323
