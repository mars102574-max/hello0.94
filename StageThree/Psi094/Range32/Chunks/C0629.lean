import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0629
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2392850432,2394947584]. -/
theorem ok :
    finalOK (runWide bank 1141 ⟨2630967682777327539605,2630969111475007762235,23744776959958,23744784913193,p0629,true⟩)
      2633273157366419814392 2633274586927823039578 23745740174367 23745748131698 = true := by decide +kernel

end Psi094.Range32.Chunks.C0629
