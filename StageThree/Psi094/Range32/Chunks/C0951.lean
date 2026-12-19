import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0951
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3068133376,3070230528]. -/
theorem ok :
    finalOK (runWide bank 1463 ⟨3373446691298684577279,3373448434989233290232,24018097293831,24018106565978,p0951,true⟩)
      3375751732088983239724 3375753476802517381937 24018848580675 24018857856918 = true := by decide +kernel

end Psi094.Range32.Chunks.C0951
