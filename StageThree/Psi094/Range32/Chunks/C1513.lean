import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1513
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4246732800
theorem step0 : Link 4246732800 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4246732800 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4246732800 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4246732800 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4246732800 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2025 (select marks 3) ⟨4669318686998436380020,4669321149701828931646,24375525832935,24375537407034,p1513,true⟩) 4671624283387734413508 4671626748550925984967 24376068665188 24376080243383 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2025 ⟨4669318686998436380020,4669321149701828931646,24375525832935,24375537407034,p1513,true⟩) 4671624283387734413508 4671626748550925984967 24376068665188 24376080243383 = true :=
  Parallel.done (i:=2025) mask leaf

end Psi094.Range32.Chunks.C1513
