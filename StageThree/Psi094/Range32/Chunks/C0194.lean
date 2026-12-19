import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0194
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1480589312,1482686464]. -/
theorem ok :
    finalOK (runWide bank 706 ⟨1627923213112297392047,1627924284884701272414,23216962619002,23216968790476,p0194,true⟩)
      1630224845764890673253 1630225918300206952330 23218518896477 23218525072047 = true := by decide +kernel

end Psi094.Range32.Chunks.C0194
