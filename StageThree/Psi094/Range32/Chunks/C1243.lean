import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1243
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3680501760
theorem step0 : Link 3680501760 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3680501760 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3680501760 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3680501760 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3680501760 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1755 (select marks 3) ⟨4046777960177181233783,4046780046937165419661,24218185441852,24218195910031,p1243,true⟩) 4049085462290606007283 4049087550251139637547 24218811763398 24218822235673 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1755 ⟨4046777960177181233783,4046780046937165419661,24218185441852,24218195910031,p1243,true⟩) 4049085462290606007283 4049087550251139637547 24218811763398 24218822235673 = true :=
  Parallel.done (i:=1755) mask leaf

end Psi094.Range32.Chunks.C1243
