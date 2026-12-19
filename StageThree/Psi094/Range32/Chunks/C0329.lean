import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0329
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1763704832,1765801984]. -/
theorem ok :
    finalOK (runWide bank 841 ⟨1939215320494010921739,1939216497258691896488,23409350987975,23409357712410,p0329,true⟩)
      1941525372949528740053 1941526550510825268480 23410657595513 23410664324044 = true := by decide +kernel

end Psi094.Range32.Chunks.C0329
