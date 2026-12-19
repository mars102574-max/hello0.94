import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0024
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1124073472,1126170624]. -/
theorem ok :
    finalOK (runWide bank 536 ⟨1235950736447782563108,1235951679653695563421,22914068340423,22914073815577,p0024,true⟩)
      1238252408793520189058 1238253352750597582137 22916117755191 22916123234441 = true := by decide +kernel

end Psi094.Range32.Chunks.C0024
