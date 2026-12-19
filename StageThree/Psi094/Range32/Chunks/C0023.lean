import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0023
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1121976320,1124073472]. -/
theorem ok :
    finalOK (runWide bank 535 ⟨1233645501300322546012,1233646443753873427539,22912015098535,22912020569593,p0023,true⟩)
      1235950736447782563108 1235951679653695563421 22914068340423 22914073815577 = true := by decide +kernel

end Psi094.Range32.Chunks.C0023
