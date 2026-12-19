import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0693
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2527068160,2529165312]. -/
theorem ok :
    finalOK (runWide bank 1205 ⟨2778533733309298810816,2778535220428840906954,23804782114096,23804790329475,p0693,true⟩)
      2780842246234268137033 2780843734281906937676 23805694191286 23805702410761 = true := by decide +kernel

end Psi094.Range32.Chunks.C0693
