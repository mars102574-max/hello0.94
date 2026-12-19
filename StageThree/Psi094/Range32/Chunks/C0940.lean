import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0940
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3045064704,3047161856]. -/
theorem ok :
    finalOK (runWide bank 1452 ⟨3348074192087188651884,3348075924045079975125,24009799078855,24009808305946,p0940,true⟩)
      3350382110336616955590 3350383843313068042530 24010556055327 24010565286514 = true := by decide +kernel

end Psi094.Range32.Chunks.C0940
