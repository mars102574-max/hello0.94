import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1286
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3770679296
theorem step0 : Link 3770679296 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3770679296 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3770679296 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3770679296 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3770679296 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1798 (select marks 3) ⟨4145940010838426750226,4145942152585352088046,24244800204497,24244810848804,p1286,true⟩) 4148241065208452457313 4148243208343497594125 24245411551369 24245422199772 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1798 ⟨4145940010838426750226,4145942152585352088046,24244800204497,24244810848804,p1286,true⟩) 4148241065208452457313 4148243208343497594125 24245411551369 24245422199772 = true :=
  Parallel.done (i:=1798) mask leaf

end Psi094.Range32.Chunks.C1286
