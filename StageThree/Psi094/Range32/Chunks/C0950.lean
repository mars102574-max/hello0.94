import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0950
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3066036224,3068133376]. -/
theorem ok :
    finalOK (runWide bank 1462 ⟨3371139493011398018830,3371141235607864114187,24017345493288,24017354761339,p0950,true⟩)
      3373446691298684577279 3373448434989233290232 24018097293831 24018106565978 = true := by decide +kernel

end Psi094.Range32.Chunks.C0950
