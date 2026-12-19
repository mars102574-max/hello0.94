import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1130
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3443523584
theorem step0 : Link 3443523584 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3443523584 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3443523584 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3443523584 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3443523584 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1642 (select marks 3) ⟨3786172293470418458197,3786174240530366773591,24145008982674,24145018988005,p1130,true⟩) 3788478185723437195901 3788480134124609884057 24145678393803 24145688403230 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1642 ⟨3786172293470418458197,3786174240530366773591,24145008982674,24145018988005,p1130,true⟩) 3788478185723437195901 3788480134124609884057 24145678393803 24145688403230 = true :=
  Parallel.done (i:=1642) mask leaf

end Psi094.Range32.Chunks.C1130
