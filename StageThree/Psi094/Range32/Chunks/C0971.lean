import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0971
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3110076416
theorem step0 : Link 3110076416 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3110076416 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3110076416 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3110076416 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3110076416 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1483 (select marks 3) ⟨3419545667872835815147,3419547432977607844213,24033026351724,24033035705791,p0971,true⟩) 3421852825821680246267 3421854591894102644210 24033767509952 24033776868115 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1483 ⟨3419545667872835815147,3419547432977607844213,24033026351724,24033035705791,p0971,true⟩) 3421852825821680246267 3421854591894102644210 24033767509952 24033776868115 = true :=
  Parallel.done (i:=1483) mask leaf

end Psi094.Range32.Chunks.C0971
