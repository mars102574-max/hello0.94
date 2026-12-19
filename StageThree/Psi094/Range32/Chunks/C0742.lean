import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0742
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2629828608,2631925760]. -/
theorem ok :
    finalOK (runWide bank 1254 ⟨2891543029993345971603,2891544562887062588379,23848607302895,23848615718978,p0742,true⟩)
      2893855600348953144607 2893857134197996605474 23849483754807 23849492174986 = true := by decide +kernel

end Psi094.Range32.Chunks.C0742
