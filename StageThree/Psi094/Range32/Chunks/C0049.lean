import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0049
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1176502272,1178599424]. -/
theorem ok :
    finalOK (runWide bank 561 ⟨1293585498501272368380,1293586460528299601177,22964191451043,22964197028597,p0049,true⟩)
      1295886688742565575495 1295887651520293069221 22966149618207 22966155199857 = true := by decide +kernel

end Psi094.Range32.Chunks.C0049
