import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0694
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2529165312,2531262464]. -/
theorem ok :
    finalOK (runWide bank 1206 ⟨2780842246234268137033,2780843734281906937676,23805694191286,23805702410761,p0694,true⟩)
      2783148943087570572122 2783150432063118343546 23806605512508 23806613736079 = true := by decide +kernel

end Psi094.Range32.Chunks.C0694
