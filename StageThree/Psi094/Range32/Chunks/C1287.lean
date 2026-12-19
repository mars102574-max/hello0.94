import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1287
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3772776448
theorem step0 : Link 3772776448 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3772776448 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3772776448 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3772776448 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3772776448 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1799 (select marks 3) ⟨4148241065208452457313,4148243208343497594125,24245411551369,24245422199772,p1287,true⟩) 4150548117852173444769 4150550262057417381252 24246022558510 24246033211009 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1799 ⟨4148241065208452457313,4148243208343497594125,24245411551369,24245422199772,p1287,true⟩) 4150548117852173444769 4150550262057417381252 24246022558510 24246033211009 = true :=
  Parallel.done (i:=1799) mask leaf

end Psi094.Range32.Chunks.C1287
