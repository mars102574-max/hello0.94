import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0077
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1235222528,1237319680]. -/
theorem ok :
    finalOK (runWide bank 589 ⟨1358129238551494172868,1358130221641951185669,23017743415843,23017749108085,p0077,true⟩)
      1360436262280596218396 1360437246124326393196 23019608573923 23019614270261 = true := by decide +kernel

end Psi094.Range32.Chunks.C0077
