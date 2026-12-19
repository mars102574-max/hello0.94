import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0925
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3013607424,3015704576]. -/
theorem ok :
    finalOK (runWide bank 1437 ⟨3313485943595694427244,3313487659757963599030,23998381444660,23998390610311,p0925,true⟩)
      3315794660625225688004 3315796377798569978552 23999146320045 23999155489792 = true := by decide +kernel

end Psi094.Range32.Chunks.C0925
