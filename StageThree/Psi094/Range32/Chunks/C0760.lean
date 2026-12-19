import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0760
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2667577344,2669674496]. -/
theorem ok :
    finalOK (runWide bank 1272 ⟨2933035605548985943522,2933037155892002313852,23864277527575,23864286017386,p0760,true⟩)
      2935341521084605240064 2935343072360034665738 23865141581682 23865150075589 = true := by decide +kernel

end Psi094.Range32.Chunks.C0760
